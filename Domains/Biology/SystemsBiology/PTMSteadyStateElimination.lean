/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elimination in single-intermediate post-translational modification networks

For the reactions `Aᵢ + Bⱼ ⇌ Y`, allow an arbitrary finite number of substrates in either
pool and independent nonnegative forward and reverse rate constants (zero means absent).
Fix the pool totals and retain the `B` concentrations. On the positive core a strongly
connected reduced `A`-cut graph with at least two vertices gives one rational reconstruction
and polynomial equations in the core alone. The two substrate balances already imply the
intermediate balance: summing the `A` balances counts every association and release once.

Two different networks illustrate why the core and graph hypotheses matter. Concentrations
on the boundary can make nonzero polynomial edge labels vanish. An intermediate which is
only consumed can also connect cut substrates before, but not after, elimination.

Reference: E. Feliu and C. Wiuf, *Variable elimination in post-translational modification
reaction networks with mass-action kinetics*, https://arxiv.org/abs/1107.3531, §§2–3.
-/

@[expose] public section

namespace PTMElimination

open Finset Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced

section SingleIntermediate

variable {I J : Type*} [Fintype I] [Fintype J]

/-- For the finite single-intermediate network `Aᵢ + Bⱼ ⇌ Y` with forward rates `k`,
reverse rates `d`, and real concentrations `a,b,y`, both substrate pools balance precisely
when the total association flux equals the total release flux in every row and column.
The intermediate's balance is the sum of the row balances.
Sources: Feliu–Wiuf, arXiv:1107.3531, equations (2.2)–(2.3), specialized here. -/
def Balanced (k d : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) (y : ℝ) : Prop :=
  (∀ i, a i * (∑ j, k i j * b j) = y * ∑ j, d i j) ∧
    ∀ j, (∑ i, a i * k i j) * b j = y * ∑ i, d i j

/-- The symbolic reduced cut graph of `Aᵢ + Bⱼ ⇌ Y` is strongly connected if every `Aᵢ`
reaches every other by edges `i → h`, `i ≠ h`, on which `i` has a positive association
rate with some core species and `h` has a positive release rate from `Y`. With nonnegative
rates and nonzero total release, these are precisely the edges with positive off-diagonal
transfer rates on the positive core after solving for `Y`.
Sources: Feliu–Wiuf, arXiv:1107.3531, Lemma 3.9 and equation (3.7), specialized here. -/
def StrongCut (k d : I → J → ℝ) : Prop := ∀ i h,
  Relation.ReflTransGen (fun i h => i ≠ h ∧ (∃ j, 0 < k i j) ∧ ∃ j, 0 < d h j) i h

/-- Eliminating the intermediate in the finite network `Aᵢ + Bⱼ ⇌ Y` with arbitrary real
rates `k,d` and real concentrations `a,b,y`: if total release `D = ∑ᵢ rᵢ` is nonzero,
the `A` balances are equivalent to `y = (∑ᵢ aᵢ sᵢ)/D` and the homogeneous cut balances
`∑ₕ (aₕ sₕ rᵢ − aᵢ sᵢ rₕ) = 0`, where `sᵢ = ∑ⱼ kᵢⱼ bⱼ` and `rᵢ = ∑ⱼ dᵢⱼ`.
Thus the off-diagonal transfer from `h` to `i` in the reduced field is `sₕ rᵢ / D`.
Sources: Feliu–Wiuf, arXiv:1107.3531, (3.2) and (3.7); specialization derived here. -/
theorem eliminateSingleIntermediate (k d : I → J → ℝ) (a : I → ℝ) (b : J → ℝ) (y : ℝ)
    (hD : (∑ i, ∑ j, d i j) ≠ 0) :
    let s := fun i => ∑ j, k i j * b j
    let r := fun i => ∑ j, d i j
    let D := ∑ i, r i
    let t := ∑ i, a i * s i
    (∀ i, a i * s i = y * r i) ↔
      y = t / D ∧ ∀ i, (∑ h, (a h * s h * r i - a i * s i * r h)) = 0 := by
  intro s r D t
  have hflux (i : I) : (∑ h, (a h * s h * r i - a i * s i * r h)) =
      t * r i - a i * s i * D := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  constructor
  · intro h
    have hy : t = y * D := by
      dsimp only [t, D]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => h i
    refine ⟨(eq_div_iff hD).2 hy.symm, fun i => ?_⟩
    rw [hflux, hy, h i]; ring
  · rintro ⟨hy, h⟩ i
    have hi := h i
    rw [hflux] at hi
    have hyp := (eq_div_iff hD).1 hy
    apply mul_right_cancel₀ hD
    linear_combination -hi - r i * hyp

variable [DecidableEq I]

/-- For finite cut indices `I` and fixed association sums `sᵢ` and release sums `rᵢ`,
the numerator weight of `Aᵢ` is `rᵢ` times the product of all `sₕ` with `h ≠ i`.
Sources: derived here from Feliu–Wiuf, arXiv:1107.3531, equations (3.11)–(3.18). -/
noncomputable def cutWeight (s r : I → ℝ) (i : I) : ℝ := r i * ∏ h ∈ univ.erase i, s h

private theorem cutWeight_balance (s r : I → ℝ) (i : I) :
    s i * cutWeight s r i = r i * ∏ h, s h := by
  unfold cutWeight
  rw [mul_left_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- **Positive-core rational parametrization for one intermediate.** Let `I,J` be finite,
with at least two cut species in `I`. In the network `Aᵢ + Bⱼ ⇌ Y` let all rates be
nonnegative (zero for absent directions), the reduced cut graph be strongly connected,
all core concentrations `bⱼ` be positive, and the cut total `T` be nonnegative. For any
real core-pool total `U`, cut vector `a`, and intermediate concentration `y`, the
nonnegative steady states with these two totals are exactly the graph of the displayed
rational reconstruction over the solutions of the displayed polynomial equations in `b`.
Here `sᵢ = ∑ⱼ kᵢⱼ bⱼ`, `rᵢ = ∑ⱼ dᵢⱼ`, `P = ∏ᵢ sᵢ`, `wᵢ = rᵢ ∏ₕ≠ᵢ sₕ`, and `Z = P + ∑ᵢ wᵢ`.
In particular `Z > 0`; the formula includes `T = 0`. This is the single-intermediate,
two-pool case, not a claim about arbitrary PTM systems.
Sources: Feliu–Wiuf, arXiv:1107.3531, Theorem 3.20; explicit specialization derived here. -/
theorem positiveCoreParametrization [Nontrivial I] (k d : I → J → ℝ)
    (hk : ∀ i j, 0 ≤ k i j) (hd : ∀ i j, 0 ≤ d i j) (hG : StrongCut k d)
    (a : I → ℝ) (b : J → ℝ) (hb : ∀ j, 0 < b j) (y T U : ℝ) (hT : 0 ≤ T) :
    let s := fun i => ∑ j, k i j * b j
    let r := fun i => ∑ j, d i j
    let P := ∏ i, s i
    let w := cutWeight s r
    let Z := P + ∑ i, w i
    0 < Z ∧
      ((Balanced k d a b y ∧ (∑ i, a i) + y = T ∧ (∑ j, b j) + y = U ∧
        (∀ i, 0 ≤ a i) ∧ 0 ≤ y) ↔
      (a = (fun i => T * w i / Z) ∧ y = T * P / Z ∧
        (∀ j, (∑ i, T * w i * k i j) * b j = T * P * ∑ i, d i j) ∧
        (U - ∑ j, b j) * Z = T * P)) := by
  intro s r P w Z
  have hs (i : I) : 0 < s i := by
    obtain ⟨h, hne⟩ := exists_ne i
    obtain he | ⟨v, hedge, _⟩ := (hG i h).cases_head
    · exact (hne he.symm).elim
    obtain ⟨j, hj⟩ := hedge.2.1
    exact (Finset.sum_pos_iff_of_nonneg (fun j _ => mul_nonneg (hk i j) (hb j).le)).2
      ⟨j, mem_univ _, mul_pos hj (hb j)⟩
  have hP : 0 < P := Finset.prod_pos fun i _ => hs i
  have hw (i : I) : 0 ≤ w i := mul_nonneg (Finset.sum_nonneg fun j _ => hd i j)
    (Finset.prod_nonneg fun h _ => (hs h).le)
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg hP (Finset.sum_nonneg fun i _ => hw i)
  have hsw (i : I) : s i * w i = r i * P := cutWeight_balance s r i
  have hrows {a' : I → ℝ} {y' : ℝ} (ha : ∀ i, a' i * s i = y' * r i) (i : I) :
      a' i * P = y' * w i := by
    apply mul_left_cancel₀ (hs i).ne'
    calc
      s i * (a' i * P) = (a' i * s i) * P := by ring
      _ = y' * (r i * P) := by rw [ha i]; ring
      _ = s i * (y' * w i) := by rw [← hsw i]; ring
  refine ⟨hZ, ?_⟩
  constructor
  · rintro ⟨⟨hrow, hcol⟩, htotal, hcore, _, _⟩
    have hyp : y * Z = T * P := by
      have hsum : (∑ i, a i) * P = y * ∑ i, w i := by
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => hrows hrow i
      dsimp only [Z]
      rw [← htotal]
      linear_combination -hsum
    have hax (i : I) : a i * Z = T * w i := by
      apply mul_right_cancel₀ hP.ne'
      calc
        a i * Z * P = (a i * P) * Z := by ring
        _ = w i * (y * Z) := by rw [hrows hrow i]; ring
        _ = T * w i * P := by rw [hyp]; ring
    refine ⟨funext fun i => (eq_div_iff hZ.ne').2 (hax i), (eq_div_iff hZ.ne').2 hyp, ?_, ?_⟩
    · intro j
      calc
        (∑ i, T * w i * k i j) * b j = ((∑ i, a i * k i j) * Z) * b j := by
          apply congrArg (· * b j)
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [← hax i]; ring
        _ = (y * Z) * ∑ i, d i j := by linear_combination Z * hcol j
        _ = T * P * ∑ i, d i j := by rw [hyp]
    · rw [← hcore, add_sub_cancel_left]; exact hyp
  · rintro ⟨ha, hy, hcol, hcore⟩
    have hax (i : I) : a i * Z = T * w i :=
      (eq_div_iff hZ.ne').1 (congrFun ha i)
    have hyp := (eq_div_iff hZ.ne').1 hy
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro i
      change a i * s i = y * r i
      apply mul_right_cancel₀ hZ.ne'
      calc
        a i * s i * Z = (a i * Z) * s i := by ring
        _ = (T * P) * r i := by rw [hax i]; linear_combination T * hsw i
        _ = y * r i * Z := by rw [← hyp]; ring
    · intro j
      apply mul_right_cancel₀ hZ.ne'
      have he : (∑ i, a i * k i j) * Z = ∑ i, T * w i * k i j := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [← hax i]; ring
      linear_combination b j * he + hcol j - (∑ i, d i j) * hyp
    · apply mul_right_cancel₀ hZ.ne'
      rw [add_mul, Finset.sum_mul, hyp]
      simp_rw [hax]
      rw [← Finset.mul_sum]
      dsimp only [Z]; ring
    · apply mul_right_cancel₀ hZ.ne'
      linear_combination hyp - hcore
    · intro i
      rw [congrFun ha i]
      exact div_nonneg (mul_nonneg hT (hw i)) hZ.le
    · rw [hy]
      exact div_nonneg (mul_nonneg hT hP.le) hZ.le

end SingleIntermediate

section Examples

/-- Cut membership for a single-intermediate network `N` on `n` substrates followed by `Y`,
whose reactions all join or release a substrate pair. The Boolean selector `c` is nonempty,
and every substrate-only source or product complex contains exactly one selected molecule,
counted with multiplicity. These are the noninteraction and closure conditions when there
is just one intermediate and there are no direct substrate conversions.
Sources: Feliu–Wiuf, arXiv:1107.3531, Definition 2.6, specialized to pair reactions. -/
def IsPairCut {n : ℕ} {ρ : Type*} (N : ReactionNetwork (Fin (n + 1)) ρ)
    (c : Fin n → Bool) : Prop :=
  let covered := fun p : Fin (n + 1) → ℕ => p (Fin.last n) = 0 →
    (∑ i : Fin n, if c i then p i.castSucc else 0) = 1
  (∃ i, c i = true) ∧ ∀ r, covered (N.src r) ∧ covered (N.prod r)

/-- The reversible unit-rate example has ordered species `(A₀,A₁,B₀,B₁,Y)`. Its six
reactions, in successive forward/reverse pairs, join `A₀+B₁`, `A₁+B₁`, and `A₁+B₀`
to `Y`. There are no other reactions.
Sources: example derived here in the setting of Feliu–Wiuf, arXiv:1107.3531, §2.1. -/
def reversibleNetwork : ReactionNetwork (Fin 5) (Fin 6) :=
  let p : Fin 5 → ℕ := ![1, 0, 0, 1, 0]
  let q : Fin 5 → ℕ := ![0, 1, 0, 1, 0]
  let r : Fin 5 → ℕ := ![0, 1, 1, 0, 0]
  let y : Fin 5 → ℕ := ![0, 0, 0, 0, 1]
  ⟨![p, y, q, y, r, y], ![y, p, y, q, y, r]⟩

/-- The association and release rates for the reversible example are both the symmetric
array `k₀₀ = 0`, `k₀₁ = k₁₀ = k₁₁ = 1`, with zero denoting the absent pair `A₀+B₀`.
Sources: example derived here in the setting of Feliu–Wiuf, arXiv:1107.3531, §2.1. -/
def threePairRates (i j : Fin 2) : ℝ := if i = 0 ∧ j = 0 then 0 else 1

private theorem reversibleField (a c b e y : ℝ) :
    reversibleNetwork.massActionField (fun _ => 1) ![a, c, b, e, y] =
      ![y - a*e, 2*y - c*(e+b), y-c*b, 2*y-(a+c)*e, a*e+c*e+c*b-3*y] := by
  funext i
  fin_cases i <;>
    norm_num [ReactionNetwork.massActionField, reversibleNetwork, Fin.sum_univ_succ,
      Fin.prod_univ_succ] <;> ring

/-- For arbitrary real concentrations in the six-reaction unit-rate network, its mass-action
field vanishes exactly when the single-intermediate row and column balances with the three
pair rates hold. Both pool totals `A₀+A₁+Y` and `B₀+B₁+Y` have zero derivative everywhere.
Sources: derived here from Feliu–Wiuf, arXiv:1107.3531, (2.2)–(2.3) and Lemma 2.9. -/
theorem reversibleBalances (a c b e y : ℝ) :
    let v := reversibleNetwork.massActionField (fun _ => 1) ![a, c, b, e, y]
    (v = 0 ↔ Balanced threePairRates threePairRates ![a, c] ![b, e] y) ∧
      v 0 + v 1 + v 4 = 0 ∧ v 2 + v 3 + v 4 = 0 := by
  dsimp only
  rw [reversibleField]
  simp [Balanced, threePairRates, funext_iff, Fin.forall_fin_succ, Fin.sum_univ_succ]
  grind

/-- At arbitrary real complementary concentrations `(u,v)` and cut concentrations `(p,q)`,
substituting the unique intermediate balance `Y = (p v + q v + q u)/3` yields
`3 ṗ = (u+v)q − 2v p` and `3 q̇ = 2v p − (u+v)q` for either choice of cut. Thus its two
symbolic edge labels are `(u+v)/3` and `2v/3`, even when the latter evaluates to zero.
Sources: derived here from Feliu–Wiuf, arXiv:1107.3531, equations (3.2) and (3.7). -/
theorem reversibleCutElimination (p q u v y : ℝ) :
    let f := reversibleNetwork.massActionField (fun _ => 1) ![p, q, u, v, y]
    let g := reversibleNetwork.massActionField (fun _ => 1) ![u, v, p, q, y]
    (f 4 = 0 ↔ y = (p*v + q*v + q*u)/3) ∧ (g 4 = 0 ↔ f 4 = 0) ∧
      (f 4 = 0 → 3*f 0 = (u+v)*q - 2*v*p ∧ 3*f 1 = 2*v*p - (u+v)*q ∧
        3*g 2 = (u+v)*q - 2*v*p ∧ 3*g 3 = 2*v*p - (u+v)*q) := by
  dsimp only
  rw [reversibleField, reversibleField]
  change (p*v + q*v + q*u - 3*y = 0 ↔ _) ∧
    (u*q + v*q + v*p - 3*y = 0 ↔ p*v + q*v + q*u - 3*y = 0) ∧
    (p*v + q*v + q*u - 3*y = 0 → 3*(y-p*v) = _ ∧ 3*(2*y-q*(v+u)) = _ ∧
      3*(y-v*p) = _ ∧ 3*(2*y-(u+v)*q) = _)
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · linarith only [h]
  · linarith only [h]
  · linarith only [h]
  · linarith only [h]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h]

/-- **Boundary counterexample with positive cut totals.** For the unit-rate reversible
network the only cuts choose exactly one member of each reacting pair, hence are the two
pools. The intermediate both forms and dissociates, and both symbolic cut graphs are
strongly connected (the two directions use the same symmetric rate table). Nevertheless
`(1,0,1,0,0)` is stationary, with both totals equal to one and `A₁`, `B₁`, and `Y` zero.
Sources: counterexample derived here to the boundary conclusion in Feliu–Wiuf,
arXiv:1107.3531, Corollary 3.21, even with positive pool totals. -/
theorem positiveTotalsBoundaryCounterexample :
    (∀ c : Fin 4 → Bool, IsPairCut reversibleNetwork c ↔
      c = ![true, true, false, false] ∨ c = ![false, false, true, true]) ∧
    (∃ p : Fin 5 → ℕ, p 4 = 0 ∧ reversibleNetwork.Reacts p ![0, 0, 0, 0, 1] ∧
      reversibleNetwork.Reacts ![0, 0, 0, 0, 1] p) ∧
    StrongCut threePairRates threePairRates ∧
    (let x : Fin 5 → ℝ := ![1, 0, 1, 0, 0]
     reversibleNetwork.massActionField (fun _ => 1) x = 0 ∧ x 0 + x 1 + x 4 = 1 ∧
       x 2 + x 3 + x 4 = 1 ∧ x 1 = 0 ∧ x 3 = 0 ∧ x 4 = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c
    have h : ∀ a b e f : Bool, IsPairCut reversibleNetwork ![a, b, e, f] ↔
        ![a, b, e, f] = ![true, true, false, false] ∨
        ![a, b, e, f] = ![false, false, true, true] := by
      intro a b e f
      unfold IsPairCut
      cases a <;> cases b <;> cases e <;> cases f <;> decide
    have hc : ![c 0, c 1, c 2, c 3] = c := by funext i; fin_cases i <;> rfl
    simpa only [hc] using h (c 0) (c 1) (c 2) (c 3)
  · exact ⟨![1, 0, 0, 1, 0], rfl, ⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩⟩
  · intro i h
    by_cases he : i = h
    · subst h; exact .refl
    · exact .single ⟨he, ⟨1, by norm_num [threePairRates]⟩, ⟨1, by norm_num [threePairRates]⟩⟩
  · dsimp only
    rw [reversibleField]
    norm_num [funext_iff, Fin.forall_fin_succ]

/-- Ordered species `(A₀,A₁,B,Y)` with just two unit-rate dissociations, `Y → A₀+B` and
`Y → A₁+B`. Both involve the same intermediate and neither has a reverse reaction.
Sources: example derived here in the setting of Feliu–Wiuf, arXiv:1107.3531, §2.1. -/
def dissociationNetwork : ReactionNetwork (Fin 4) (Fin 2) :=
  ⟨fun _ => ![0, 0, 0, 1], ![![1, 0, 1, 0], ![0, 1, 1, 0]]⟩

private theorem dissociationField (a c b y : ℝ) :
    dissociationNetwork.massActionField (fun _ => 1) ![a, c, b, y] = ![y, y, 2*y, -2*y] := by
  funext i
  fin_cases i <;> norm_num [ReactionNetwork.massActionField, dissociationNetwork,
    Fin.sum_univ_succ, Fin.prod_univ_succ] <;> ring

/-- **Losing a cut connection after eliminating an intermediate.** In the two-dissociation
network `Y → A₀+B, Y → A₁+B`, the full vector field is zero precisely at `Y = 0`:
the eliminated cut equations are identically zero, although both cut substrates are
linked to `Y`. The two displayed distinct steady states have the same positive core `B=1`
and lie in the same stoichiometric class, so no total from the orthogonal complement of the
stoichiometric subspace distinguishes them. Both have cut total `A₀+A₁+Y=1` and core-pool
total `B+Y=1`.
Sources: derived here using Feliu–Wiuf, arXiv:1107.3531, §2.1, Definition 2.6, and the
component distinction following Lemma 3.9 and in Theorem 3.20. -/
theorem positiveCoreNoninjectivity :
    (∀ a c b y : ℝ, dissociationNetwork.massActionField (fun _ => 1) ![a, c, b, y] = 0 ↔
      y = 0) ∧
    (let x : Fin 4 → ℝ := ![1/4, 3/4, 1, 0]
     let z : Fin 4 → ℝ := ![3/4, 1/4, 1, 0]
     x ≠ z ∧ z - x ∈ dissociationNetwork.stoichiometricSubspace ∧
       dissociationNetwork.massActionField (fun _ => 1) x = 0 ∧
       dissociationNetwork.massActionField (fun _ => 1) z = 0 ∧
       (∀ i, 0 ≤ x i ∧ 0 ≤ z i) ∧ x 2 = 1 ∧ z 2 = 1 ∧
       x 0 + x 1 + x 3 = 1 ∧ z 0 + z 1 + z 3 = 1 ∧ x 2 + x 3 = 1 ∧ z 2 + z 3 = 1) := by
  constructor
  · intro a c b y
    rw [dissociationField]
    constructor
    · intro h; exact congrFun h 0
    · rintro rfl; norm_num [funext_iff, Fin.forall_fin_succ]
  · intro x z
    let v (r : Fin 2) (i : Fin 4) : ℝ := dissociationNetwork.prod r i -
      (dissociationNetwork.src r i : ℝ)
    have hv (r : Fin 2) : v r ∈ dissociationNetwork.stoichiometricSubspace :=
      Submodule.subset_span ⟨r, rfl⟩
    have he : z - x = (1/2 : ℝ) • (v 0 - v 1) := by
      funext i
      fin_cases i <;> norm_num [x, z, v, dissociationNetwork]
    refine ⟨fun h => ?_, he ▸ dissociationNetwork.stoichiometricSubspace.smul_mem _
      (dissociationNetwork.stoichiometricSubspace.sub_mem (hv 0) (hv 1)), ?_⟩
    · have h₀ := congrFun h 0
      norm_num [x, z] at h₀
    · dsimp only [x, z]
      rw [dissociationField, dissociationField]
      norm_num [funext_iff, Fin.forall_fin_succ]

/-- In the unit-rate dissociation network the two `A` substrates are a cut, each linked
through a release of `Y` to its pair with `B`. After eliminating `Y = 0`, the coefficient
from `i` to a distinct `j` is the cut drift at the `i`th basis vector. Even allowing an
arbitrary positive core value in testing each coefficient, the resulting paths reach only
their starting vertex: both reduced components are singletons.
Sources: derived here from Feliu–Wiuf, arXiv:1107.3531, Definition 2.6 and the graph
following equation (3.8). -/
theorem dissociationCutComponents :
    IsPairCut dissociationNetwork ![true, true, false] ∧
    dissociationNetwork.Reacts ![0, 0, 0, 1] ![1, 0, 1, 0] ∧
    dissociationNetwork.Reacts ![0, 0, 0, 1] ![0, 1, 1, 0] ∧
    (let edge := fun i j : Fin 2 => i ≠ j ∧ ∃ b : ℝ, 0 < b ∧
        dissociationNetwork.massActionField (fun _ => 1)
          ![if i = 0 then 1 else 0, if i = 1 then 1 else 0, b, 0]
          (if j = 0 then 0 else 1) ≠ 0
     ∀ i j, Relation.ReflTransGen edge i j ↔ i = j) := by
  refine ⟨?_, ⟨0, rfl, rfl⟩, ⟨1, rfl, rfl⟩, ?_⟩
  · unfold IsPairCut; decide
  · intro edge i j
    constructor
    · intro hp
      obtain he | ⟨v, hv, _⟩ := hp.cases_head
      · exact he
      · obtain ⟨_, b, _, h⟩ := hv
        exact (h (congrFun ((positiveCoreNoninjectivity.1 _ _ b 0).2 rfl) _)).elim
    · rintro rfl; exact .refl

end Examples

end PTMElimination
