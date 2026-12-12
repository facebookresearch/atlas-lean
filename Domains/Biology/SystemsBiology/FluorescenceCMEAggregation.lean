/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.UniformAggregation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic.Ring

/-!
# Fluorescence-grid aggregation of the chemical master equation

The count axis is all of `ℕ`, not a truncation. Phase is never aggregated. In column convention,
interface currents express both the fine block-tridiagonal matrix and its closure on bins
without multiplying infinite matrices. Summing a current difference over a bin leaves only its
two boundary currents. A singleton grid gives the original equation, but a general uniform
lift is an approximation. Exact conversion of units does not make that approximation exact.

The operator here is the production, degradation and switching term `A` of §III-A; the separate
replication term `D` in equation (3) is not part of Theorem III.1.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory.StateAggregation

namespace FluorescenceCME

variable {G : Type*}

/-- Given positive integer bin sizes `m`, the first protein count in zero-based bin `i` is
`∑ k < i, m k`. Bin zero thus starts at zero.

Sources: Mirtabatabaei, Bullo and Khammash, arXiv:1104.1803v1, §III-A, proof of III.1. -/
def binStart (m : ℕ → ℕ+) (i : ℕ) : ℕ := ∑ k ∈ range i, (m k : ℕ)

private theorem start_succ (m : ℕ → ℕ+) (i : ℕ) :
    binStart m (i + 1) = binStart m i + m i := sum_range_succ _ _

/-- The partial sums of strictly positive integer bin sizes increase strictly.

Sources: Derived here from arXiv:1104.1803v1, §III-A, consecutive count groups. -/
theorem binStart_strictMono (m : ℕ → ℕ+) : StrictMono (binStart m) :=
  strictMono_nat_of_lt_succ fun i => by rw [start_succ]; exact Nat.lt_add_of_pos_right (m i).pos

/-- For positive integer sizes `m`, `binIndex m x` is the least bin whose excluded upper
endpoint exceeds protein count `x`.

Sources: arXiv:1104.1803v1, §III-A, proof of III.1, consecutive count groups. -/
def binIndex (m : ℕ → ℕ+) (x : ℕ) : ℕ := Nat.find (p := fun i => x < binStart m (i + 1))
  ⟨x, lt_of_lt_of_le (Nat.lt_succ_self x) ((binStart_strictMono m).id_le _)⟩

/-- For positive sizes `m`, count `x` has bin label `i` exactly on the half-open interval
`[binStart m i, binStart m (i+1))`. In particular no boundary count belongs to two bins.

Sources: Derived here from the consecutive groups in arXiv:1104.1803v1, §III-A. -/
theorem binIndex_eq_iff (m : ℕ → ℕ+) (x i : ℕ) : binIndex m x = i ↔
    binStart m i ≤ x ∧ x < binStart m (i + 1) := by
  rw [binIndex, Nat.find_eq_iff]
  constructor
  · rintro ⟨hi, hmin⟩
    refine ⟨?_, hi⟩
    cases i with
    | zero => simp [binStart]
    | succ k => exact not_lt.mp (hmin k (Nat.lt_succ_self _))
  · rintro ⟨hlo, hhi⟩
    exact ⟨hhi, fun k hk => not_lt.mpr (((binStart_strictMono m).monotone hk).trans hlo)⟩

/-- For positive integer sizes `m`, bin `i` consists of all counts from `binStart m i` up to
but excluding `binStart m (i+1)`.

Sources: arXiv:1104.1803v1, §III-A, consecutive count groups in (9). -/
def cell (m : ℕ → ℕ+) (i : ℕ) : Finset ℕ := Ico (binStart m i) (binStart m (i + 1))

private theorem card_cell (m : ℕ → ℕ+) (i : ℕ) : (cell m i).card = (m i : ℕ) := by
  simp [cell, start_succ]

/-- Given positive integer bin sizes and real configuration weights `p`, the `(i,g)` entry
of `E p` is the sum over protein counts in bin `i` at fixed phase `g`. For a probability law
this is the joint probability of bin and phase, not the phase-marginal histogram height.

Sources: arXiv:1104.1803v1, §III-A, `Pagg = EP`, and the phase blocks in (9). -/
noncomputable def binMass (m : ℕ → ℕ+) (p : ℕ → G → ℝ) (i : ℕ) (g : G) : ℝ :=
  cellMass (cell m) (fun x => p x g) i

/-- For any phase type and positive count-bin sizes, if all initial configuration weights
are nonnegative and their sum over count and phase is one, the phase-preserving bin masses
are again nonnegative and sum to one over bin and phase.

Sources: Derived here from the probability aggregation `Pagg = EP` in arXiv:1104.1803v1, §III-A. -/
theorem binMass_probability (m : ℕ → ℕ+) (p : ℕ → G → ℝ) (hp : ∀ x g, 0 ≤ p x g)
    (hs : HasSum (fun z : ℕ × G => p z.1 z.2) 1) :
    (∀ i g, 0 ≤ binMass m p i g) ∧ HasSum (fun z : ℕ × G => binMass m p z.1 z.2) 1 := by
  classical
  constructor
  · intro i g
    exact sum_nonneg (s := cell m i) (f := fun x => p x g) fun x _ => hp x g
  let label (z : ℕ × G) := (binIndex m z.1, z.2)
  have hbin (z : ℕ × G) : (∑' a : label ⁻¹' {z}, p a.val.1 a.val.2) = binMass m p z.1 z.2 := by
    obtain ⟨i, g⟩ := z
    have hf : label ⁻¹' {(i, g)} = ↑(cell m i ×ˢ ({g} : Finset G)) := by
      ext ⟨x, h⟩
      change (binIndex m x, h) = (i, g) ↔ (x, h) ∈ cell m i ×ˢ ({g} : Finset G)
      simp only [Prod.mk.injEq, mem_product, mem_singleton, binIndex_eq_iff, cell, mem_Ico]
    rw [hf, Finset.tsum_subtype' _ (fun a : ℕ × G => p a.1 a.2), sum_product]
    simp [binMass, cellMass]
  simpa only [hbin] using hs.tsum_fiberwise label

/-- For a nonnegative observed fluorescence width `Δ` and positive conversion `μ`, the
integer count width selected by (10) is `n` exactly when `μn ≤ Δ < μ(n+1)`. It can be zero
when the observed width is smaller than one count; only positive sizes define count bins.

Sources: arXiv:1104.1803v1, §III-A, equation (10). -/
theorem roundedWidth_iff {Δ μ : ℝ} (hΔ : 0 ≤ Δ) (hμ : 0 < μ) (n : ℕ) :
    ⌊Δ / μ⌋₊ = n ↔ μ * n ≤ Δ ∧ Δ < μ * (n + 1) := by
  rw [Nat.floor_eq_iff (div_nonneg hΔ hμ.le), le_div_iff₀ hμ, div_lt_iff₀ hμ]
  simp only [mul_comm μ]

/-- For positive integer bin sizes, lift a real bin-by-phase vector by assigning each count
`x` in bin `i` and phase `g` the uniform share `q i g / m i`.

Sources: arXiv:1104.1803v1, §III-A, (6) and the phase-preserving disaggregation in (9). -/
noncomputable def redistribute (m : ℕ → ℕ+) (q : ℕ → G → ℝ) (x : ℕ) (g : G) : ℝ :=
  uniformLift (cell m) (binIndex m) (fun i => q i g) x

private theorem lift_apply (m : ℕ → ℕ+) (q : ℕ → G → ℝ) (x : ℕ) (g : G) :
    redistribute m q x g = q (binIndex m x) g / ((m (binIndex m x) : ℕ) : ℝ) := by
  simp [redistribute, uniformLift, card_cell]

/-- With positive integer bin sizes and any real bin-by-phase vector `q`, `E(Fq) = q`.

Sources: Derived here from arXiv:1104.1803v1, §III-A, (6). -/
theorem binMass_redistribute (m : ℕ → ℕ+) (q : ℕ → G → ℝ) : binMass m (redistribute m q) = q := by
  funext i g
  exact congrFun (cellMass_uniformLift (cell m) (binIndex m)
    (fun j => card_pos.mp (by rw [card_cell]; exact (m j).pos))
    (fun j x hx => (binIndex_eq_iff m x j).2 (mem_Ico.mp hx)) (fun j => q j g)) i

/-- For real widths `w`, phase rates `b`, loss rate `γ`, and bin weights `p`, the net current
into bin `i` from below is the previous bin's production `b g * p (i-1) g / w (i-1)` (zero
at `i=0`) minus `γ * (∑ k < i, w k) * p i g / w i`. Physical widths are positive; the
algebraic formula on other inputs uses total real division.

Sources: arXiv:1104.1803v1, §III-A, Theorem III.1, equations (8)–(9), in flux form. -/
noncomputable def edgeCurrent (w : ℕ → ℝ) (b : G → ℝ) (γ : ℝ) (p : ℕ → G → ℝ)
    (i : ℕ) (g : G) : ℝ :=
  (if i = 0 then 0 else b g / w (i - 1) * p (i - 1) g) -
    γ * (∑ k ∈ range i, w k) / w i * p i g

/-- For finitely many phases, real widths `w`, phase-switching matrix `K` in column
convention, phase production rates `b`, loss rate `γ`, and weights `p`, the forward operator
is `∑ h, K g h * p i h + Jᵢ − Jᵢ₊₁` at bin `i`, phase `g`, with `J` the net interface
current. Unit widths give the count CME; histogram widths and fluorescence rates give `A_f`.
Positivity and generator assumptions are not needed to define the algebraic operator.

Sources: arXiv:1104.1803v1, §III-A, Theorem III.1, equations (4), (8) and (9). -/
noncomputable def gridRhs [Fintype G] (w : ℕ → ℝ) (K : Matrix G G ℝ) (b : G → ℝ) (γ : ℝ)
    (p : ℕ → G → ℝ) (i : ℕ) (g : G) : ℝ :=
  (∑ h, K g h * p i h) + (edgeCurrent w b γ p i g - edgeCurrent w b γ p (i + 1) g)

private theorem boundary_current (m : ℕ → ℕ+) (b : G → ℝ) (γ : ℝ) (q : ℕ → G → ℝ)
    (i : ℕ) (g : G) : edgeCurrent 1 b γ (redistribute m q) (binStart m i) g =
      edgeCurrent (fun k => ((m k : ℕ) : ℝ)) b γ q i g := by
  have hl : binIndex m (binStart m i) = i :=
    (binIndex_eq_iff ..).2 ⟨le_rfl, binStart_strictMono m (Nat.lt_succ_self _)⟩
  have hs : (binStart m i : ℝ) = ∑ k ∈ range i, ((m k : ℕ) : ℝ) := by simp [binStart]
  simp only [edgeCurrent, Pi.one_apply, sum_const, card_range, nsmul_eq_mul, mul_one, div_one,
    lift_apply, hl, ← hs]
  cases i with
  | zero => simp [binStart]
  | succ k =>
    have hb : binStart m k < binStart m (k + 1) := binStart_strictMono m (Nat.lt_succ_self k)
    have hpos : binStart m (k + 1) ≠ 0 := by omega
    have hp : binIndex m (binStart m (k + 1) - 1) = k := (binIndex_eq_iff ..).2 (by omega)
    simp only [hpos, ite_false, Nat.succ_ne_zero, Nat.add_one_sub_one, hp]
    ring

private theorem sum_current_diff (J : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Ico a b, (J k - J (k + 1)) = J a - J b := by
  calc
    _ = -(∑ k ∈ Ico a b, (J (k + 1) - J k)) := by rw [← sum_neg_distrib]; simp only [neg_sub]
    _ = J a - J b := by rw [sum_Ico_sub J hab, neg_sub]

/-- For positive integer sizes `m`, any finite phase set, real `K,b,γ` and coarse weights
`q`, applying the count CME to the uniform lift and summing over bins gives exactly (9):
production out of bin `i` has rate `b g / m i`, degradation to the previous bin has rate
`γ * (∑ k < i, m k) / m i`, and phase switching is unchanged. This is `EAF`, not `EA=EAFE`.

Sources: arXiv:1104.1803v1, §III-A, proof of Theorem III.1, equations (4), (7), (9). -/
theorem aggregate_count_rhs [Fintype G] (m : ℕ → ℕ+) (K : Matrix G G ℝ) (b : G → ℝ) (γ : ℝ)
    (q : ℕ → G → ℝ) : binMass m (gridRhs 1 K b γ (redistribute m q)) =
      gridRhs (fun k => ((m k : ℕ) : ℝ)) K b γ q := by
  funext i g
  have hp (h : G) : ∑ x ∈ cell m i, redistribute m q x h = q i h :=
    congrFun (congrFun (binMass_redistribute m q) i) h
  unfold binMass cellMass gridRhs
  rw [sum_add_distrib, sum_comm]
  simp_rw [← mul_sum, hp]
  rw [show cell m i = Ico (binStart m i) (binStart m (i + 1)) from rfl,
    sum_current_diff (fun x => edgeCurrent 1 b γ (redistribute m q) x g)
      ((binStart_strictMono m (Nat.lt_succ_self i)).le), boundary_current, boundary_current]

/-- For a nonzero real conversion factor `μ`, arbitrary widths `w` and real coefficients on
finitely many phases, scaling both the widths and production rates by `μ` leaves the whole
operator unchanged. For a positive fluorescence conversion this is the exact-calibration case;
no equality is asserted for rounded count groups.

Sources: arXiv:1104.1803v1, §III-A, proof of III.1 after (10); exact scaling derived here. -/
theorem gridRhs_scale [Fintype G] (w : ℕ → ℝ) (K : Matrix G G ℝ) (b : G → ℝ) (γ : ℝ)
    {μ : ℝ} (hμ : μ ≠ 0) : gridRhs (fun k => μ * w k) K (fun g => μ * b g) γ =
      gridRhs w K b γ := by
  have hc (p : ℕ → G → ℝ) (i : ℕ) (g : G) :
      edgeCurrent (fun k => μ * w k) (fun h => μ * b h) γ p i g = edgeCurrent w b γ p i g := by
    simp only [edgeCurrent, ← mul_sum, mul_div_mul_left _ _ hμ,
      show ∀ s : ℝ, γ * (μ * s) = μ * (γ * s) from fun s => by ring]
  funext p i g
  simp only [gridRhs, hc]

/-- If all protein bins contain one count, summing the fine vector leaves every count and
phase entry unchanged, for arbitrary real weights.

Sources: Derived here from the singleton case of arXiv:1104.1803v1, §III-A, `E`. -/
theorem binMass_unit (p : ℕ → G → ℝ) : binMass (fun _ => 1) p = p := by
  funext i g
  simp [binMass, cellMass, cell, binStart]

/-- The entry at destination `r`, source `s` of the block-tridiagonal fluorescence generator
is the `r` coordinate of the forward operator on the unit mass at `s`, for finite decidable
phases and real widths, switching matrix, phase production rates and loss rate.

Sources: arXiv:1104.1803v1, §III-A, Theorem III.1, (8), column convention. -/
noncomputable def gridMatrix [Fintype G] [DecidableEq G] (w : ℕ → ℝ) (K : Matrix G G ℝ)
    (b : G → ℝ) (γ : ℝ) : Matrix (ℕ × G) (ℕ × G) ℝ := fun r s =>
  gridRhs w K b γ (fun i g => if (i, g) = s then 1 else 0) r.1 r.2

/-- For a finite decidable phase set, positive grid widths, nonnegative production and loss
rates and nonnegative off-diagonal entries of `K`, every off-diagonal grid entry is nonnegative.

Sources: Derived here from arXiv:1104.1803v1, §III-A, (8). -/
theorem gridMatrix_offDiag_nonneg [Fintype G] [DecidableEq G] {w : ℕ → ℝ} {K : Matrix G G ℝ}
    {b : G → ℝ} {γ : ℝ} (hw : ∀ i, 0 < w i) (hK : ∀ g h, g ≠ h → 0 ≤ K g h)
    (hb : ∀ g, 0 ≤ b g) (hγ : 0 ≤ γ) {r s : ℕ × G} (hrs : r ≠ s) :
    0 ≤ gridMatrix w K b γ r s := by
  obtain ⟨i, g⟩ := r
  let p (k : ℕ) (h : G) : ℝ := if (k, h) = s then 1 else 0
  have hp (k h) : 0 ≤ p k h := by dsimp [p]; split <;> norm_num
  have hz : p i g = 0 := ite_eq_right hrs
  have hph : 0 ≤ ∑ h, K g h * p i h := by
    apply sum_nonneg fun h _ => ?_
    by_cases he : g = h
    · subst h; simp [hz]
    · exact mul_nonneg (hK g h he) (hp i h)
  have hu : 0 ≤ (if i = 0 then 0 else b g / w (i - 1) * p (i - 1) g) := by
    split
    · exact le_rfl
    · exact mul_nonneg (div_nonneg (hb g) (hw _).le) (hp _ _)
  have hd : 0 ≤ γ * (∑ k ∈ range (i + 1), w k) / w (i + 1) * p (i + 1) g :=
    mul_nonneg (div_nonneg (mul_nonneg hγ (sum_nonneg fun k _ => (hw k).le)) (hw _).le) (hp _ _)
  change 0 ≤ gridRhs w K b γ p i g
  simpa only [gridRhs, edgeCurrent, Nat.succ_ne_zero, ite_false, Nat.add_one_sub_one, hz,
    mul_zero, sub_zero, zero_sub, sub_neg_eq_add] using add_nonneg hph (add_nonneg hu hd)

/-- For finite decidable phases and any real coefficients, if each column of `K` sums to zero,
then each whole column of the countably indexed grid matrix has sum zero. No truncation,
positivity of rates, or assumption on a solution's tail is required.

Sources: Derived here from arXiv:1104.1803v1, §III-A, (8) and Remark 2. -/
theorem gridMatrix_hasSum_column [Fintype G] [DecidableEq G] (w : ℕ → ℝ) (K : Matrix G G ℝ)
    (b : G → ℝ) (γ : ℝ) (hK : ∀ h, ∑ g, K g h = 0) (s : ℕ × G) :
    HasSum (fun r => gridMatrix w K b γ r s) 0 := by
  let p (i : ℕ) (g : G) : ℝ := if (i, g) = s then 1 else 0
  have hp {i : ℕ} (hi : i ≠ s.1) (g : G) : p i g = 0 :=
    ite_eq_right (fun h => hi (congrArg Prod.fst h))
  have far {i : ℕ} (hi : s.1 + 1 < i) (g : G) : edgeCurrent w b γ p i g = 0 := by
    simp [edgeCurrent, show i ≠ 0 by omega, hp (i := i - 1) (by omega), hp (i := i) (by omega)]
  have hphase (i : ℕ) : ∑ g, ∑ h, K g h * p i h = 0 := by
    rw [sum_comm]; simp_rw [← sum_mul, hK, zero_mul, sum_const_zero]
  let region := range (s.1 + 2) ×ˢ (univ : Finset G)
  have outside : ∀ r ∉ region, gridMatrix w K b γ r s = 0 := by
    rintro ⟨i, g⟩ hr
    have hi : s.1 + 2 ≤ i := by simpa [region] using hr
    change gridRhs w K b γ p i g = 0
    simp [gridRhs, hp (i := i) (by omega), far (i := i) (by omega), far (i := i+1) (by omega)]
  have total : ∑ r ∈ region, gridMatrix w K b γ r s = 0 := by
    rw [show region = range (s.1 + 2) ×ˢ (univ : Finset G) from rfl, sum_product]
    change ∑ i ∈ range (s.1 + 2), ∑ g, gridRhs w K b γ p i g = 0
    simp only [gridRhs, sum_add_distrib, hphase, zero_add]
    rw [sum_comm]
    refine sum_eq_zero fun g _ => ?_
    rw [sum_range_sub' (fun k => edgeCurrent w b γ p k g), far (i := s.1 + 2) (by omega)]
    simp [edgeCurrent]
  exact total ▸ hasSum_sum_of_ne_finset_zero outside

/-- With all bin sizes equal to one and any real weights, uniform redistribution is the
identity at every count and phase.

Sources: Derived here from arXiv:1104.1803v1, §III-A, (6). -/
theorem redistribute_unit (q : ℕ → G → ℝ) : redistribute (fun _ => 1) q = q := by
  funext x g
  have h : binIndex (fun _ => 1) x = x := (binIndex_eq_iff ..).2 (by simp [binStart])
  simp [lift_apply, h]

/-- For finitely many phases, real widths `Δ`, phase matrix `K`, production rates `b`, loss `γ`,
initial weights `q₀` and a real trajectory `q`, the conservative grid ODE requires zero column
sums of `K`, `q 0 = q₀`, and component derivatives `A_f q` on the fixed half-line `[0,∞)`.
Thus the derivative is one-sided at zero and two-sided at positive times. This is the algebraic
model of Remark 2: it assumes neither nonnegative rates nor probability-valued solutions.

Sources: arXiv:1104.1803v1, §III-A, (7)–(8) and Remark 2. -/
def SolvesConservativeGridODE [Fintype G] (Δ : ℕ → ℝ) (K : Matrix G G ℝ) (b : G → ℝ) (γ : ℝ)
    (q₀ : ℕ → G → ℝ) (q : ℝ → ℕ → G → ℝ) : Prop :=
  (∀ h, ∑ g, K g h = 0) ∧ q 0 = q₀ ∧ ∀ t, 0 ≤ t → ∀ i g,
    HasDerivWithinAt (fun s => q s i g) (gridRhs Δ K b γ (q t) i g) (Set.Ici 0) t

/-- For finitely many phases and real coefficients, a fluorescence CME solution solves the
conservative grid ODE (zero column sums of `K`, initial data `q₀`, and derivative `A_f q` on
`[0,∞)`). Its widths `Δ` are positive, production `b` and loss `γ` are nonnegative, and the
off-diagonal entries of `K` are nonnegative. This last condition, not implied by Remark 2's
column sums, makes `Kᵀ` a Markov rate matrix. At every nonnegative time all joint bin/phase
weights are nonnegative and their sum is one. For initial count data `p₀` take `q₀ = binMass m p₀`.

Sources: arXiv:1104.1803v1, §III-A, Theorem III.1, (7)–(8) and Remark 2. -/
def IsFluorescenceCME [Fintype G] (Δ : ℕ → ℝ) (K : Matrix G G ℝ) (b : G → ℝ) (γ : ℝ)
    (q₀ : ℕ → G → ℝ) (q : ℝ → ℕ → G → ℝ) : Prop :=
  SolvesConservativeGridODE Δ K b γ q₀ q ∧ (∀ i, 0 < Δ i) ∧ (∀ g h, g ≠ h → 0 ≤ K g h) ∧
    (∀ g, 0 ≤ b g) ∧ 0 ≤ γ ∧ ∀ t, 0 ≤ t →
      (∀ i g, 0 ≤ q t i g) ∧ HasSum (fun z : ℕ × G => q t z.1 z.2) 1

/-- For a fluorescence CME solution on finitely many phases (positive widths, nonnegative
production and loss, and a probability-valued solution of the conservative ODE on `[0,∞)`),
the off-diagonal switching condition and the ODE's zero column sums make the transpose of its
column-convention phase matrix a rate matrix in the row convention.

Sources: Derived here from arXiv:1104.1803v1, §III-A, Theorem III.1 and Remark 2. -/
theorem IsFluorescenceCME.phaseRateMatrix [Fintype G] {Δ : ℕ → ℝ} {K : Matrix G G ℝ}
    {b : G → ℝ} {γ : ℝ} {q₀ : ℕ → G → ℝ} {q : ℝ → ℕ → G → ℝ}
    (hq : IsFluorescenceCME Δ K b γ q₀ q) : ProbabilityTheory.IsRateMatrix Kᵀ :=
  ⟨fun ⦃i j⦄ hij => hq.2.2.1 j i hij.symm, hq.1.1⟩

/-- For any real bin-by-phase vector on finitely many phases, its phase marginal at bin `i`
is `∑ g, p i g`. Applied to a fluorescence CME solution at time `t ≥ 0`, this is the
probability of the observed fluorescence bin regardless of phase.

Sources: arXiv:1104.1803v1, §III-A, Theorem III.1 and its histogram interpretation. -/
noncomputable def histogramMass [Fintype G] (p : ℕ → G → ℝ) (i : ℕ) : ℝ := ∑ g, p i g

/-- For finite phases, any fluorescence CME solution (positive widths, nonnegative production,
loss and off-diagonal switching rates, zero switching column sums, and a probability-valued
solution with initial data `q₀` on `[0,∞)`) has a nonnegative, normalized phase-marginal
histogram at each time `t ≥ 0`.

Sources: Derived here from the probability interpretation in arXiv:1104.1803v1, §III-A, III.1. -/
theorem IsFluorescenceCME.histogram_probability [Fintype G] {Δ : ℕ → ℝ} {K : Matrix G G ℝ}
    {b : G → ℝ} {γ : ℝ} {q₀ : ℕ → G → ℝ} {q : ℝ → ℕ → G → ℝ}
    (hq : IsFluorescenceCME Δ K b γ q₀ q) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ histogramMass (q t) i) ∧ HasSum (histogramMass (q t)) 1 := by
  obtain ⟨hpos, hsum⟩ := hq.2.2.2.2.2 t ht
  exact ⟨fun i => sum_nonneg (s := univ) (f := q t i) fun g _ => hpos i g,
    hsum.prod_fiberwise fun i => hasSum_fintype (q t i)⟩

end FluorescenceCME
