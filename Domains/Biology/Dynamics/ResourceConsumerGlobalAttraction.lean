/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Domains.Biology.Epidemiology.SEIRGlobalStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.CompactSublevelLaSalle
import MathlibExt.Analysis.ODE.LaSalle

/-!
# Global attraction in logistic resource–consumer systems

A resource $x$ with logistic growth (rate $r$, carrying capacity $K$) feeds $n$ consumers
$y_1, \dots, y_n$ with capture rates $q_i$, conversion efficiencies $c_i$, death rates $\mu_i$
and interference competition coefficients $M_{ij}$:
$x' = x\,(r(1 - x/K) - \sum_j q_j y_j)$ and $y_i' = y_i\,(c_i q_i x - \mu_i - \sum_j M_{ij} y_j)$.
This is the Lotka–Volterra field `MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField`
with the growth vector `growth` and the interaction matrix `interaction`.

## Main results

* `WantedExt.Biology.ResourceConsumerGlobalAttractionWanted.coexistence_attracts_positiveOrthant`:
  let $r, K > 0$, let the $q_i$, $c_i$ and $\mu_i$ be positive, and let $M$ have nonnegative
  entries and a positive diagonal. Let $e$ be an equilibrium with all coordinates positive, and
  suppose that the efficiency-weighted competition matrix $L_c(M)$ (`weightedCompetition`) is
  positive definite, or that two distinct consumers $i, j$ make up the whole consumer set and
  $(c_j M_{ij} + c_i M_{ji})/2 < \sqrt{c_i M_{ii} c_j M_{jj}}$. Then from every initial state
  with all coordinates positive there is a solution on $[0, \infty)$, and every solution on
  $[0, \infty)$ from such a state converges to $e$.

## Implementation notes

* The theorem and the definitions it uses keep the full names they had in the wanted module, so
  that their pages stay linked.
* Take the weights $w = 1$ for the resource and $w = 1/c_i$ for consumer $i$, and
  $g(a, s) = s - a - a \log(s/a)$ (`MathlibExt.Biology.Epidemiology.SEIRVital.volterra`). Along
  the field, the Lyapunov function $V(z) = \sum_k w_k\, g(e_k, z_k)$ on the open positive orthant
  has derivative $-(r/K)(x - e_x)^2 - u^\top L_c(M)\, u$, where $u_i = y_i - e_{y_i}$: the
  capture and conversion terms cancel. When $L_c(M)$ is positive definite, this derivative is
  negative away from $e$.
* The sublevel sets of $V$ in the open positive orthant are compact, so
  `MathlibExt.Analysis.ODE.CompactSublevelLaSalle.compact_sublevel_forward_invariance_lasalle`
  gives solutions on $[0, \infty)$ that stay in them. A solution from a positive state stays
  positive (`MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul`) and in
  the sublevel set of its initial state, and LaSalle's invariance principle
  (`MathlibExt.Analysis.ODE.tendsto_of_lasalle`) gives its convergence to $e$.
* In the two-consumer case, $L_c(M)$ is a $2 \times 2$ matrix with positive diagonal entries
  $a, d$ and off-diagonal entry $b$; squaring the square-root inequality gives $b^2 < ad$, so it
  is positive definite.
* The proof does not use the positivity of the $q_i$ or of the $\mu_i$.
-/

@[expose] public section

namespace WantedExt.Biology.ResourceConsumerGlobalAttractionWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra

/-- The growth-rate vector of the resource–consumer system: `r` for the resource (coordinate
`none`) and `-μ i` for consumer `i` (coordinate `some i`). -/
noncomputable def growth {n : ℕ} (r : ℝ) (μ : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => r
  | some i => -μ i

/-- The `(n+1)×(n+1)` interaction matrix of the resource–consumer system, indexed by the
resource `none` and the consumers `some i`: resource–resource entry `-r / K` (logistic
self-limitation), resource–consumer entries `-q j` (capture), consumer–resource entries
`c i * q i` (conversion) and consumer–consumer entries `-M i j` (interference competition). -/
noncomputable def interaction {n : ℕ} (r K : ℝ) (q c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none, none => -r / K
  | none, some j => -q j
  | some i, none => c i * q i
  | some i, some j => -M i j

/-- The efficiency-weighted symmetrization `L_c(M)`: diagonal entries `M i i / c i`
and off-diagonal entries `(M i j / c i + M j i / c j) / 2`. -/
noncomputable def weightedCompetition {n : ℕ} (c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then M i i / c i else (M i j / c i + M j i / c j) / 2

open Matrix Set
open MathlibExt.Biology.Epidemiology.SEIRVital
  (volterra volterra_nonneg hasDerivAt_volterra le_of_volterra_le)

/-! ### The weighted interaction form -/

/-- The weights of the Lyapunov function: $1$ for the resource and $1 / c_i$ for consumer
$i$. -/
private noncomputable def weight {n : ℕ} (c : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => 1
  | some i => 1 / c i

/-- The weights are positive when the $c_i$ are. -/
private theorem weight_pos {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) (k : Option (Fin n)) :
    0 < weight c k := by
  cases k with
  | none => exact one_pos
  | some i => exact one_div_pos.2 (hc i)

/-- Every entry of $L_c(M)$, diagonal ones included, is $(M_{ij}/c_i + M_{ji}/c_j)/2$. -/
private theorem weightedCompetition_apply {n : ℕ} (c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    weightedCompetition c M i j = (M i j / c i + M j i / c j) / 2 := by
  unfold weightedCompetition
  split_ifs with h
  · subst h
    ring
  · rfl

/-- The weighted form $\sum_k w_k u_k (B u)_k$ of the interaction matrix $B$ is
$-(r/K) u_0^2 - v^\top L_c(M)\, v$, where $u_0$ is the resource coordinate of $u$ and $v$ its
consumer part, when every $c_i$ is nonzero: the capture and conversion terms cancel. -/
private theorem sum_weight_mul_mulVec {n : ℕ} (r K : ℝ) (q c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) (hc : ∀ i, c i ≠ 0) (u : Option (Fin n) → ℝ) :
    ∑ k, weight c k * u k * (interaction r K q c M *ᵥ u) k =
      -(r / K) * u none ^ 2 -
        (fun i => u (some i)) ⬝ᵥ (weightedCompetition c M *ᵥ fun i => u (some i)) := by
  have hL : (fun i => u (some i)) ⬝ᵥ (weightedCompetition c M *ᵥ fun i => u (some i)) =
      ∑ i, ∑ j, M i j / c i * u (some i) * u (some j) := by
    simp only [dotProduct, mulVec, weightedCompetition_apply, Finset.mul_sum]
    have hsym : ∑ i, ∑ j, M j i / c j * u (some i) * u (some j) =
        ∑ i, ∑ j, M i j / c i * u (some i) * u (some j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    calc ∑ i, ∑ j, u (some i) * ((M i j / c i + M j i / c j) / 2 * u (some j))
        = (∑ i, ∑ j, M i j / c i * u (some i) * u (some j) +
            ∑ i, ∑ j, M j i / c j * u (some i) * u (some j)) / 2 := by
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, ∑ j, M i j / c i * u (some i) * u (some j) := by
          rw [hsym]
          ring
  rw [hL]
  simp only [Fintype.sum_option, mulVec, dotProduct, weight, interaction]
  have hcross : ∑ i, 1 / c i * u (some i) * (c i * q i * u none + ∑ j, -M i j * u (some j)) =
      ∑ i, q i * u (some i) * u none - ∑ i, ∑ j, M i j / c i * u (some i) * u (some j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci := hc i
    rw [mul_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [hcross, mul_add, Finset.mul_sum]
  have hq : ∑ i, 1 * u none * (-q i * u (some i)) = -∑ i, q i * u (some i) * u none := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq]
  ring

/-- For positive $c_i$, nonnegative $M_{ij}$ and positive $M_{ii}$, the two-consumer
square-root inequality makes $L_c(M)$ positive definite. -/
private theorem posDef_of_two_consumers {n : ℕ} {c : Fin n → ℝ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hc : ∀ i, 0 < c i) (hM : ∀ i j, 0 ≤ M i j) (hMdiag : ∀ i, 0 < M i i)
    (h : ∃ i j : Fin n, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
      (c j * M i j + c i * M j i) / 2 < Real.sqrt (c i * M i i * c j * M j j)) :
    (weightedCompetition c M).PosDef := by
  obtain ⟨i, j, hij, hall, hlt⟩ := h
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext a b
    simp only [conjTranspose_apply, star_trivial, weightedCompetition_apply]
    ring
  have huniv : (Finset.univ : Finset (Fin n)) = {i, j} := by
    ext k
    simpa using hall k
  have hs0 : 0 ≤ (c j * M i j + c i * M j i) / 2 := by
    have := hM i j; have := hM j i; have := hc i; have := hc j
    positivity
  have hsq : ((c j * M i j + c i * M j i) / 2) ^ 2 < c i * M i i * c j * M j j := by
    rw [Real.lt_sqrt hs0] at hlt
    exact hlt
  simp only [star_trivial, dotProduct, mulVec, huniv, Finset.sum_pair hij,
    weightedCompetition_apply]
  have hci := hc i
  have hcj := hc j
  have hxij : x i ≠ 0 ∨ x j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (funext fun k => by rcases hall k with rfl | rfl <;> simp [hcon.1, hcon.2])
  set a := M i i / c i
  set d := M j j / c j
  set b := (M i j / c i + M j i / c j) / 2
  have ha : 0 < a := div_pos (hMdiag i) hci
  have hb : b = ((c j * M i j + c i * M j i) / 2) / (c i * c j) := by
    simp only [b]
    field_simp
  have hdisc : b ^ 2 < a * d := by
    rw [hb]
    have e1 : a * d = (c i * M i i * c j * M j j) / (c i * c j) ^ 2 := by
      simp only [a, d]
      field_simp
    rw [e1, div_pow]
    exact div_lt_div_of_pos_right hsq (by positivity)
  have hq : x i * ((M i i / c i + M i i / c i) / 2 * x i + b * x j) +
      x j * ((M j i / c j + M i j / c i) / 2 * x i + (M j j / c j + M j j / c j) / 2 * x j) =
      a * x i ^ 2 + 2 * b * x i * x j + d * x j ^ 2 := by
    simp only [a, b, d]
    ring
  rw [hq]
  by_cases hy : x j = 0
  · have hxi : x i ≠ 0 := hxij.resolve_right (not_not.2 hy)
    rw [hy]
    have := mul_pos ha (pow_pos (abs_pos.2 hxi) 2)
    rw [sq_abs] at this
    linarith
  · have key : a * (a * x i ^ 2 + 2 * b * x i * x j + d * x j ^ 2) =
        (a * x i + b * x j) ^ 2 + (a * d - b ^ 2) * x j ^ 2 := by ring
    have h1 : 0 < (a * d - b ^ 2) * x j ^ 2 := by
      have := pow_pos (abs_pos.2 hy) 2
      rw [sq_abs] at this
      exact mul_pos (sub_pos.2 hdisc) this
    have h2 : 0 < a * (a * x i ^ 2 + 2 * b * x i * x j + d * x j ^ 2) := by
      rw [key]
      nlinarith [sq_nonneg (a * x i + b * x j)]
    exact pos_of_mul_pos_right h2 ha.le

/-! ### The Lyapunov function -/

section Lyapunov

variable {ι : Type*} [Fintype ι]

/-- The weighted Volterra sum $V(z) = \sum_k w_k\, g(e_k, z_k)$, with
$g(a, s) = s - a - a \log(s/a)$. -/
private noncomputable def volterraSum (w e z : ι → ℝ) : ℝ := ∑ k, w k * volterra (e k) (z k)

/-- The linear map $v \mapsto \sum_k w_k (1 - e_k/z_k)\, v_k$: the derivative of `volterraSum`
at a state $z$ with positive coordinates (`hasFDerivAt_volterraSum`). -/
private noncomputable def volterraSumDeriv (w e z : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ k, (w k * (1 - e k / z k)) • ContinuousLinearMap.proj k

/-- The derivative of `volterraSum` at a state with positive coordinates, for positive $e$. -/
private theorem hasFDerivAt_volterraSum {w e z : ι → ℝ} (he : ∀ k, 0 < e k)
    (hz : ∀ k, 0 < z k) : HasFDerivAt (volterraSum w e) (volterraSumDeriv w e z) z := by
  unfold volterraSum volterraSumDeriv
  refine HasFDerivAt.fun_sum fun k _ => ?_
  have := HasDerivAt.comp_hasFDerivAt (f := fun z : ι → ℝ => z k) z
    ((hasDerivAt_volterra (he k).ne' (hz k).ne').const_mul (w k))
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) k z)
  simpa [Function.comp_def, smul_smul] using this

/-- `volterraSumDeriv` evaluated at a vector $v$. -/
private theorem volterraSumDeriv_apply (w e z v : ι → ℝ) :
    volterraSumDeriv w e z v = ∑ k, w k * (1 - e k / z k) * v k := by
  simp [volterraSumDeriv, smul_eq_mul]

/-- Along the Lotka–Volterra field with growth vector $g$ and interaction matrix $B$, for an
equilibrium $e$ with positive coordinates and a state $z$ with positive coordinates, the
derivative of `volterraSum` is $\sum_k w_k (z - e)_k (B (z - e))_k$. -/
private theorem volterraSumDeriv_lvField {w e z g : ι → ℝ} {B : Matrix ι ι ℝ}
    (he : ∀ k, 0 < e k) (hz : ∀ k, 0 < z k) (heq : lvField g B e = 0) :
    volterraSumDeriv w e z (lvField g B z) = ∑ k, w k * (z - e) k * (B *ᵥ (z - e)) k := by
  rw [volterraSumDeriv_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : g k + ∑ j, B k j * e j = 0 := by
    have := congrFun heq k
    simp only [lvField, Pi.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (he k).ne'
  have hzk := (hz k).ne'
  simp only [lvField, Pi.sub_apply, mulVec, dotProduct]
  have hsplit : ∑ j, B k j * (z j - e j) =
      (g k + ∑ j, B k j * z j) - (g k + ∑ j, B k j * e j) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hk, sub_zero]
  field_simp

/-- `volterraSum` is $C^1$ on the open positive orthant, for positive $e$. -/
private theorem contDiffOn_volterraSum {w e : ι → ℝ} (he : ∀ k, 0 < e k) :
    ContDiffOn ℝ 1 (volterraSum w e) {z | ∀ k, 0 < z k} := by
  have : volterraSum w e = fun z => ∑ k, w k * volterra (e k) (z k) := rfl
  rw [this]
  refine ContDiffOn.sum fun k _ => contDiffOn_const.mul ?_
  have hproj : ContDiff ℝ 1 (fun z : ι → ℝ => z k) := contDiff_apply ℝ (fun _ : ι => ℝ) k
  have hlog : ContDiffOn ℝ 1 (fun z : ι → ℝ => Real.log (z k / e k)) {z | ∀ k, 0 < z k} :=
    (hproj.contDiffOn.div_const (e k)).log fun z hz => (div_pos (hz k) (he k)).ne'
  exact (hproj.contDiffOn.sub contDiffOn_const).sub (contDiffOn_const.mul hlog)

/-- An upper bound from a sublevel bound: for $a, s > 0$, $g(a, s) \le C$ gives
$s \le 2 (C + a \log 2)$. -/
private theorem le_of_volterra_le_const {a s C : ℝ} (ha : 0 < a) (hs : 0 < s)
    (h : volterra a s ≤ C) : s ≤ 2 * (C + a * Real.log 2) := by
  have h1 := Real.log_le_sub_one_of_pos (show 0 < s / (2 * a) by positivity)
  have h2 : Real.log (s / a) = Real.log (s / (2 * a)) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by norm_num)]
    congr 1
    field_simp
  have h3 : a * Real.log (s / a) ≤ s / 2 - a + a * Real.log 2 := by
    rw [h2, mul_add]
    have : a * Real.log (s / (2 * a)) ≤ a * (s / (2 * a) - 1) :=
      mul_le_mul_of_nonneg_left h1 ha.le
    have e : a * (s / (2 * a) - 1) = s / 2 - a := by field_simp
    linarith
  unfold volterra at h
  linarith

/-- For positive $w$ and $e$, the sublevel sets of `volterraSum` in the open positive orthant are
compact. -/
private theorem isCompact_volterraSum_le {w e : ι → ℝ} (hw : ∀ k, 0 < w k) (he : ∀ k, 0 < e k)
    (c : ℝ) : IsCompact {z : ι → ℝ | (∀ k, 0 < z k) ∧ volterraSum w e z ≤ c} := by
  set lo : ι → ℝ := fun k => e k * Real.exp (-(c / w k + e k) / e k)
  set hi : ι → ℝ := fun k => 2 * (c / w k + e k * Real.log 2)
  have hlo : ∀ k, 0 < lo k := fun k => mul_pos (he k) (Real.exp_pos _)
  have hterm : ∀ z : ι → ℝ, (∀ k, 0 < z k) → volterraSum w e z ≤ c →
      ∀ k, volterra (e k) (z k) ≤ c / w k := fun z hz hc k => by
    have hle : w k * volterra (e k) (z k) ≤ volterraSum w e z :=
      Finset.single_le_sum (f := fun k => w k * volterra (e k) (z k))
        (fun j _ => mul_nonneg (hw j).le (volterra_nonneg (he j) (hz j))) (Finset.mem_univ k)
    rw [le_div_iff₀ (hw k)]
    linarith [mul_comm (w k) (volterra (e k) (z k))]
  have hset : {z : ι → ℝ | (∀ k, 0 < z k) ∧ volterraSum w e z ≤ c} =
      pi univ (fun k => Icc (lo k) (hi k)) ∩ {z | volterraSum w e z ≤ c} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc]
    constructor
    · rintro ⟨hz, hc⟩
      exact ⟨fun k => ⟨le_of_volterra_le (he k) (hz k) (hterm z hz hc k),
        le_of_volterra_le_const (he k) (hz k) (hterm z hz hc k)⟩, hc⟩
    · rintro ⟨hb, hc⟩
      exact ⟨fun k => lt_of_lt_of_le (hlo k) (hb k).1, hc⟩
  rw [hset]
  have hcont : ContinuousOn (volterraSum w e) (pi univ fun k => Icc (lo k) (hi k)) := by
    unfold volterraSum volterra
    refine continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ?_
    refine ((continuous_apply k).continuousOn.sub continuousOn_const).sub
      (continuousOn_const.mul (ContinuousOn.log ((continuous_apply k).continuousOn.div_const _)
        fun z hz => ?_))
    exact (div_pos ((hlo k).trans_le (hz k (mem_univ k)).1) (he k)).ne'
  exact (isCompact_univ_pi fun k => isCompact_Icc).of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed (isClosed_set_pi fun k _ => isClosed_Icc) isClosed_Iic)
    inter_subset_left

/-- A Lotka–Volterra field is $C^1$. -/
private theorem contDiff_lvField {g : ι → ℝ} {B : Matrix ι ι ℝ} : ContDiff ℝ 1 (lvField g B) := by
  refine contDiff_pi.2 fun i => ?_
  unfold lvField
  exact (contDiff_apply ℝ (fun _ : ι => ℝ) i).mul (contDiff_const.add
    (ContDiff.sum fun j _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : ι => ℝ) j)))

end Lyapunov

/-- For `r, K > 0`, positive `q i`, `c i` and `μ i`, and a competition matrix `M` with
nonnegative entries and positive diagonal, a strictly positive coexistence equilibrium attracts
the open positive orthant when the efficiency-weighted competition matrix is positive definite.
The resource is `z none = x` and consumers are `z (some i) = y_i`; the reused Lotka–Volterra
field gives `x' = x * (r * (1 - x / K) - ∑ j, q j * y_j)` and
`y_i' = y_i * (c i * q i * x - μ i - ∑ j, M i j * y_j)`.
Each positive initial state admits a solution on `[0, ∞)`, and every such solution converges
to the specified equilibrium. Derivatives at zero are taken within `[0, ∞)`.
The proof does not use the positivity of the `q i` or of the `μ i`; the statement keeps these
hypotheses as part of the model.

The alternative criterion covers the two-consumer corollary: two distinct indices `i,j`
exhaust the consumer set and `(c j * M i j + c i * M j i) / 2` is strictly less than
`sqrt (c i * M i i * c j * M j j)`. For `n = 2`, take `i = 0` and `j = 1`.

Sources: B. S. Goh, "Global stability in many-species systems", The American Naturalist
111 (1977), 135–143, https://doi.org/10.1086/283144;
M. Clenet, F. Massol and J. Najim, "Impact of a block structure on the Lotka-Volterra model",
Peer Community Journal 4 (2024), e86, https://doi.org/10.24072/pcjournal.460,
preprint arXiv:2311.09470, Section 2 and Theorem 1,
https://doi.org/10.48550/arXiv.2311.09470. -/
theorem coexistence_attracts_positiveOrthant (n : ℕ) (r K : ℝ)
    (q c μ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Option (Fin n) → ℝ) (hr : 0 < r) (hK : 0 < K)
    (_hq : ∀ i, 0 < q i) (hc : ∀ i, 0 < c i) (_hμ : ∀ i, 0 < μ i)
    (hM : ∀ i j, 0 ≤ M i j) (hMdiag : ∀ i, 0 < M i i)
    (he_pos : ∀ k, 0 < e k)
    (he : lvField (growth r μ) (interaction r K q c M) e = 0)
    (hcompetition : (weightedCompetition c M).PosDef ∨
      ∃ i j : Fin n, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
        (c j * M i j + c i * M j i) / 2 < Real.sqrt (c i * M i i * c j * M j j)) :
    ∀ z₀ : Option (Fin n) → ℝ, (∀ k, 0 < z₀ k) →
      (∃ z : ℝ → Option (Fin n) → ℝ, z 0 = z₀ ∧
        IsIntegralCurveOn z (fun _ => lvField (growth r μ) (interaction r K q c M))
          (Set.Ici 0)) ∧
      ∀ z : ℝ → Option (Fin n) → ℝ, z 0 = z₀ →
        IsIntegralCurveOn z (fun _ => lvField (growth r μ) (interaction r K q c M))
          (Set.Ici 0) → Tendsto z atTop (𝓝 e) := by
  have hPD : (weightedCompetition c M).PosDef :=
    hcompetition.elim id (posDef_of_two_consumers hc hM hMdiag)
  set F := lvField (growth r μ) (interaction r K q c M) with hF
  set w : Option (Fin n) → ℝ := weight c with hw
  have hwpos : ∀ k, 0 < w k := weight_pos hc
  set D : Set (Option (Fin n) → ℝ) := {z | ∀ k, 0 < z k} with hD
  have hDopen : IsOpen D := by
    have : D = ⋂ k, {z : Option (Fin n) → ℝ | 0 < z k} := by
      ext z
      simp [D]
    rw [this]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_apply k)
  have hVd : ∀ z ∈ D, HasFDerivAt (volterraSum w e) (volterraSumDeriv w e z) z :=
    fun z hz => hasFDerivAt_volterraSum he_pos hz
  -- the derivative of the Lyapunov function along the field
  have hdot : ∀ z ∈ D, volterraSumDeriv w e z (F z) = -(r / K) * (z - e) none ^ 2 -
      (fun i => (z - e) (some i)) ⬝ᵥ (weightedCompetition c M *ᵥ fun i => (z - e) (some i)) :=
    fun z hz => by
      rw [volterraSumDeriv_lvField he_pos hz he]
      exact sum_weight_mul_mulVec r K q c M (fun i => (hc i).ne') (z - e)
  have hquad : ∀ y : Fin n → ℝ, 0 ≤ y ⬝ᵥ (weightedCompetition c M *ᵥ y) := fun y => by
    by_cases hy : y = 0
    · simp [hy]
    · simpa using (hPD.dotProduct_mulVec_pos hy).le
  have hle : ∀ z ∈ D, volterraSumDeriv w e z (F z) ≤ 0 := fun z hz => by
    rw [hdot z hz]
    have h1 := hquad (fun i => (z - e) (some i))
    have h2 : 0 ≤ r / K * (z - e) none ^ 2 := by positivity
    linarith
  have heq0 : ∀ z ∈ D, volterraSumDeriv w e z (F z) = 0 → z = e := fun z hz h0 => by
    rw [hdot z hz] at h0
    have h1 := hquad (fun i => (z - e) (some i))
    have h2 : 0 ≤ r / K * (z - e) none ^ 2 := by positivity
    have hnone : (z - e) none = 0 := by
      have h3 : r / K * (z - e) none ^ 2 = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h | h
      · exact absurd h (div_pos hr hK).ne'
      · exact (pow_eq_zero_iff two_ne_zero).1 h
    have hsome : (fun i => (z - e) (some i)) = 0 := by
      by_contra hne
      have := hPD.dotProduct_mulVec_pos hne
      simp only [star_trivial] at this
      linarith
    funext k
    cases k with
    | none => simpa [sub_eq_zero] using hnone
    | some i => simpa [sub_eq_zero] using congrFun hsome i
  -- solutions that stay in the sublevel sets
  have hFC : ContDiff ℝ 1 F := contDiff_lvField
  have hFL : LocallyLipschitz F := hFC.locallyLipschitz
  have hfderiv : ∀ z ∈ D, fderiv ℝ (volterraSum w e) z = volterraSumDeriv w e z :=
    fun z hz => (hVd z hz).fderiv
  have hlip : ∀ p ∈ (univ : Set ℝ) ×ˢ D, ∃ C : NNReal, ∃ s ∈ 𝓝 p,
      ∀ t : ℝ, ∀ u v : Option (Fin n) → ℝ, (t, u) ∈ s ∩ ((univ : Set ℝ) ×ˢ D) →
        (t, v) ∈ s ∩ ((univ : Set ℝ) ×ˢ D) →
        dist ((fun p : ℝ × (Option (Fin n) → ℝ) => F p.2) (t, u))
          ((fun p : ℝ × (Option (Fin n) → ℝ) => F p.2) (t, v)) ≤ C * dist u v := by
    intro p _
    obtain ⟨C, U, hU, hL⟩ := hFL p.2
    refine ⟨C, (univ : Set ℝ) ×ˢ U, prod_mem_nhds univ_mem hU, fun t u v hu hv => ?_⟩
    exact hL.dist_le_mul u hu.1.2 v hv.1.2
  have hsol := fun c₀ : ℝ =>
    (MathlibExt.Analysis.ODE.CompactSublevelLaSalle.compact_sublevel_forward_invariance_lasalle
      hDopen (fun p : ℝ × (Option (Fin n) → ℝ) => F p.2)
      (hFC.continuous.comp continuous_snd).continuousOn hlip (volterraSum w e)
      (contDiffOn_volterraSum he_pos) c₀ _ rfl (isCompact_volterraSum_le hwpos he_pos c₀) 0
      (fun t _ x hx => by rw [hfderiv x hx]; exact hle x hx)).1
  intro z₀ hz₀
  refine ⟨?_, fun z hz0 hz => ?_⟩
  · obtain ⟨x, hx0, hxD, -, -⟩ := hsol (volterraSum w e z₀) z₀ ⟨hz₀, le_rfl⟩
    exact ⟨x, hx0, fun t ht => (hxD t ht).2.hasDerivWithinAt⟩
  -- any solution stays positive and in the sublevel set of its initial state
  set c₀ := volterraSum w e z₀
  have hKc : IsCompact {x ∈ D | volterraSum w e x ≤ c₀} := isCompact_volterraSum_le hwpos he_pos c₀
  have hcont : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousWithinAt
  have hpos : ∀ t, 0 ≤ t → z t ∈ D := fun t ht k => by
    refine MathlibExt.Analysis.ODE.BarrierDissipation.pos_of_hasDerivWithinAt_eq_mul
      (d := fun t => z t k)
      (g := fun t => growth r μ k + ∑ j, interaction r K q c M k j * z t j) ?_
      (fun s hs => ?_) (by rw [hz0]; exact hz₀ k) ht
    · have hs : ContinuousOn (fun t => ∑ j, interaction r K q c M k j * z t j) (Ici 0) :=
        continuousOn_finsetSum Finset.univ fun j _ =>
          ContinuousOn.mul (f := fun _ => interaction r K q c M k j) (g := fun t => z t j)
            continuousOn_const ((continuous_apply j).comp_continuousOn hcont)
      exact continuousOn_const.add hs
    · have := (hasDerivWithinAt_pi.1 (hz s hs)) k
      simp only [F, lvField] at this
      convert this using 1
      ring
  have hanti : AntitoneOn (fun t => volterraSum w e (z t)) (Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t => volterraSumDeriv w e (z t) (F (z t))) (convex_Ici 0)
      (fun t ht => (hVd _ (hpos t ht)).continuousAt.comp_continuousWithinAt (hcont t ht))
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Ici] at ht
      exact ((hVd _ (hpos t (mem_Ioi.1 ht).le)).comp_hasDerivWithinAt t
        (hz t (mem_Ici.2 (mem_Ioi.1 ht).le))).mono interior_subset
    · rw [interior_Ici] at ht
      exact hle _ (hpos t (mem_Ioi.1 ht).le)
  have hzK : ∀ t, 0 ≤ t → z t ∈ {x ∈ D | volterraSum w e x ≤ c₀} := fun t ht =>
    ⟨hpos t ht, by simpa [hz0] using hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht⟩
  -- LaSalle's invariance principle
  have hinv : MathlibExt.Analysis.ODE.IsForwardInvariant F {x ∈ D | volterraSum w e x ≤ c₀} :=
    fun x hx => by
      obtain ⟨φ, hφ0, hφD, -, hφK⟩ := hsol c₀ x hx
      exact ⟨φ, fun t ht => (hφD t ht).2.hasDerivWithinAt, hφ0, fun t ht => hφK t ht⟩
  obtain ⟨L, hL⟩ := hFL.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hKc
  refine MathlibExt.Analysis.ODE.tendsto_of_lasalle hKc hL hinv hz hzK
    (fun x hx => hVd x hx.1) (fun x hx => hle x hx.1) fun x hx => ?_
  have := MathlibExt.Analysis.ODE.largestForwardInvariantSubset_subset hx
  exact heq0 x this.1.1 this.2

end WantedExt.Biology.ResourceConsumerGlobalAttractionWanted
