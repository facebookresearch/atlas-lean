/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.EckartYoungFrobenius
public import MathlibExt.Analysis.InnerProductSpace.RepresenterTheorem
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairwise metric learning with and without a semidefinite constraint

For a finite sample of labeled pairs in `ℝᵖ`, write `uᵢ` for each pair's difference and
`dᵢ = uᵢᵀ M uᵢ` for its score. At price `C > 0`, minimize the squared Frobenius norm plus the
slack penalty, `‖M‖_F² + C ∑ᵢ zᵢ`, over symmetric real matrices `M`, unrestricted real thresholds
`γ`, and slacks `zᵢ ≥ 0`. A positive pair requires
`dᵢ ≤ γ − 1 + zᵢ`; a negative pair requires `dᵢ ≥ γ + 1 − zᵢ`.

Without the positive semidefinite constraint, every minimizing matrix is a linear combination
of the sampled `uᵢ uᵢᵀ`. If `M` must also be positive semidefinite, this can fail: for negative
difference `(1,0)`, positive difference `(1,1)`, and `C = 6`, a minimum is attained, but no
minimizing matrix lies in that span.

Source: Vert, Qiu and Noble, *A new pairwise kernel for biological network inference with
support vector machines* (2007), <https://doi.org/10.1186/1471-2105-8-S10-S8>, equations
(8)–(10) and Theorem 1. The counterexample concerns the constrained part of that theorem.
-/

@[expose] public section

namespace PairwiseMetric

open Matrix Matrix.EckartYoungFrobenius
open scoped RealInnerProductSpace

variable {p n : ℕ}

/-- One observed pair of real feature vectors; `positive` means that a small score is desired. -/
structure Pair (p : ℕ) where
  left : Fin p → ℝ
  right : Fin p → ℝ
  positive : Bool

/-- The sampled self-outer product of the difference of the two feature vectors. -/
def Pair.outer (t : Pair p) : Matrix (Fin p) (Fin p) ℝ :=
  vecMulVec (t.left - t.right) (t.left - t.right)

/-- The quadratic score of a pair under a real square matrix, not assumed positive semidefinite. -/
def Pair.score (t : Pair p) (M : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  (t.left - t.right) ⬝ᵥ M.mulVec (t.left - t.right)

/-- For a finite sample, matrix `M` and real threshold `γ`, each slack `zᵢ` is nonnegative.
The quadratic score must be at most `γ − 1 + zᵢ` for a positive pair and at least `γ + 1 − zᵢ`
for a negative pair. These inequalities alone impose neither symmetry nor semidefiniteness. -/
def Margins (T : Fin n → Pair p) (M : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (z : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ z i ∧ if (T i).positive then (T i).score M ≤ γ - 1 + z i
    else γ + 1 - z i ≤ (T i).score M

/-- Squared Frobenius norm plus the slack price times the finite sum of slacks. -/
def objective (C : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → ℝ) : ℝ :=
  frobSq M + C * ∑ i, z i

/-- The least nonnegative slack for the observed label at a given matrix and threshold. -/
noncomputable def Pair.hinge (t : Pair p) (M : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) : ℝ :=
  max 0 (if t.positive then 1 + t.score M - γ else 1 + γ - t.score M)

/-- At any matrix and threshold, a finite sample satisfies the margins exactly when each slack
is at least its signed hinge loss. -/
theorem margins_iff (T : Fin n → Pair p) (M : Matrix (Fin p) (Fin p) ℝ) (γ : ℝ) (z : Fin n → ℝ) :
    Margins T M γ z ↔ ∀ i, (T i).hinge M γ ≤ z i := by
  apply forall_congr'
  intro i
  cases h : (T i).positive <;> simp only [h, Pair.hinge, Bool.false_eq_true, ite_false, ite_true,
    max_le_iff] <;> apply and_congr_right <;> intro _ <;> constructor <;> intro h' <;> linarith

/-- At positive slack price, for a finite sample, fixed matrix and threshold, the hinge tuple
is feasible and minimizes cost, with equality only for that tuple. -/
theorem hinge_elimination (T : Fin n → Pair p) (M : Matrix (Fin p) (Fin p) ℝ) (γ C : ℝ)
    (hC : 0 < C) :
    let h := fun i => (T i).hinge M γ
    Margins T M γ h ∧ ∀ z, Margins T M γ z →
      objective C M h ≤ objective C M z ∧ (objective C M h = objective C M z ↔ h = z) := by
  dsimp only
  refine ⟨(margins_iff ..).2 (fun _ => le_rfl), fun z hz => ?_⟩
  have h := (margins_iff ..).1 hz
  refine ⟨add_le_add_right (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) hC.le) _,
    ?_⟩
  simp only [objective, add_right_inj, mul_right_inj' hC.ne',
    Finset.sum_eq_sum_iff_of_le (fun i _ => h i), Finset.mem_univ, forall_true_left, funext_iff]

private abbrev Flat (p : ℕ) := EuclideanSpace ℝ (Fin p × Fin p)

private def pack (M : Matrix (Fin p) (Fin p) ℝ) : Flat p :=
  WithLp.toLp 2 fun ij => M ij.1 ij.2

private def unpack (x : Flat p) : Matrix (Fin p) (Fin p) ℝ := of fun i j => x (i, j)

private theorem norm_pack (M : Matrix (Fin p) (Fin p) ℝ) : ‖pack M‖ ^ 2 = frobSq M := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  rfl

private theorem score_inner (t : Pair p) (M : Matrix (Fin p) (Fin p) ℝ) :
    ⟪pack t.outer, pack M⟫ = t.score M := by
  simp [pack, Pair.outer, Pair.score, PiLp.inner_apply, Fintype.sum_prod_type,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec, Finset.mul_sum, mul_left_comm]

private def unpackLinear : Flat p →ₗ[ℝ] Matrix (Fin p) (Fin p) ℝ where
  toFun := unpack
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For any finite training sample and any margin-feasible matrix, threshold and slacks, the
sampled outer-product span contains a symmetric matrix with the same scores and feasible slacks.
Its squared Frobenius norm and the squared residual norm sum to the original squared norm. -/
theorem relaxed_projection (T : Fin n → Pair p) (M : Matrix (Fin p) (Fin p) ℝ)
    {γ : ℝ} {z : Fin n → ℝ} (hz : Margins T M γ z) :
    ∃ c : Fin n → ℝ, let S := ∑ i, c i • (T i).outer
      S.IsSymm ∧ (∀ i, (T i).score S = (T i).score M) ∧ Margins T S γ z ∧
      frobSq M = frobSq S + frobSq (M - S) := by
  let L := fun i => InnerProductSpace.toDual ℝ (Flat p) (pack (T i).outer)
  obtain ⟨s, hs, he, hn⟩ :=
    MathlibExt.Analysis.InnerProductSpace.RepresenterTheorem.exists_mem_span_norm_sq_add L (pack M)
  simp only [L, LinearIsometryEquiv.symm_apply_apply] at hs
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs
  let S := ∑ i, c i • (T i).outer
  have hu : S = unpack s := by
    have eq := congrArg (unpackLinear (p := p)) hc
    have hk (A : Matrix (Fin p) (Fin p) ℝ) : unpackLinear (pack A) = A := rfl
    change S = unpackLinear s
    simpa only [map_sum, map_smul, hk, S] using eq
  have hpack : pack S = s := by rw [hu]; rfl
  have scores (i) : (T i).score S = (T i).score M := by
    simpa only [L, InnerProductSpace.toDual_apply_apply, ← hpack, score_inner] using he i
  refine ⟨c, Matrix.IsSymm.ext (fun i j => ?_), scores, ?_, ?_⟩
  · change (∑ k, c k • (T k).outer) j i = (∑ k, c k • (T k).outer) i j
    simp [Matrix.sum_apply, Pair.outer, Matrix.vecMulVec, mul_comm]
  · intro i
    simpa only [← scores i] using hz i
  · rw [← hpack] at hn
    change ‖pack M‖ ^ 2 = ‖pack S‖ ^ 2 + ‖pack (M - S)‖ ^ 2 at hn
    simpa only [norm_pack] using hn

/-- For finite labeled pairs of real vectors, suppose a matrix, real threshold and slacks satisfy
`Margins`: slacks are nonnegative, scores of positive pairs are at most `γ − 1 + zᵢ`, and scores
of negative pairs are at least `γ + 1 − zᵢ`. If the cost `‖M‖_F² + C ∑ᵢ zᵢ` is no larger than
that of any symmetric competitor at any real threshold and feasible slacks, the matrix is a finite
real linear combination of the sampled self-outer products. No PSD constraint is imposed. -/
theorem expansion_of_relaxed_minimum (T : Fin n → Pair p) (C γ : ℝ)
    (M : Matrix (Fin p) (Fin p) ℝ) (z : Fin n → ℝ) (hz : Margins T M γ z)
    (hmin : ∀ (S : Matrix (Fin p) (Fin p) ℝ) (δ : ℝ) (w : Fin n → ℝ),
      S.IsSymm → Margins T S δ w → objective C M z ≤ objective C S w) :
    ∃ c : Fin n → ℝ, ∑ i, c i • (T i).outer = M := by
  obtain ⟨c, hsym, _, hfeas, he⟩ := relaxed_projection T M hz
  let S := ∑ i, c i • (T i).outer
  have h := hmin S γ z hsym hfeas
  have hz' : ‖pack (M - S)‖ ^ 2 = 0 := by
    rw [norm_pack]; unfold objective at h; change frobSq M = frobSq S + _ at he
    nlinarith [sq_nonneg ‖pack (M - S)‖, norm_pack (M - S)]
  have h0 : pack (M - S) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (pack (M - S))])
  exact ⟨c, (sub_eq_zero.mp (congrArg unpack h0)).symm⟩

private theorem score_midpoint (t : Pair p) (A B : Matrix (Fin p) (Fin p) ℝ) :
    t.score ((2 : ℝ)⁻¹ • (A + B)) = (t.score A + t.score B) / 2 := by
  simp [Pair.score, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_smul,
    ← smul_eq_mul, div_eq_inv_mul]

private theorem frobSq_midpoint (A B : Matrix (Fin p) (Fin p) ℝ) :
    4 * frobSq ((2 : ℝ)⁻¹ • (A + B)) + frobSq (A - B) = 2 * (frobSq A + frobSq B) := by
  simp only [frobSq, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    Finset.mul_sum, mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- For a finite labelled sample at a fixed slack price, two globally minimizing feasible PSD
fits have the same matrix. No equality of their free thresholds or slacks is asserted. -/
theorem psd_minimum_matrix_unique (T : Fin n → Pair p) (C : ℝ)
    {A B : Matrix (Fin p) (Fin p) ℝ} {α β : ℝ} {v w : Fin n → ℝ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hv : Margins T A α v) (hw : Margins T B β w)
    (hA : ∀ (S : Matrix (Fin p) (Fin p) ℝ) δ z, S.PosSemidef → Margins T S δ z →
      objective C A v ≤ objective C S z)
    (hB : ∀ (S : Matrix (Fin p) (Fin p) ℝ) δ z, S.PosSemidef → Margins T S δ z →
      objective C B w ≤ objective C S z) : A = B := by
  let S := (2 : ℝ)⁻¹ • (A + B)
  let z := fun i => (v i + w i) / 2
  have hs : S.PosSemidef := (ha.add hb).smul (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
  have hm : Margins T S ((α + β)/2) z := by
    intro i
    obtain ⟨v0, vm⟩ := hv i
    obtain ⟨w0, wm⟩ := hw i
    dsimp only [z, S]
    rw [score_midpoint]
    cases h : (T i).positive <;> simp only [h, Bool.false_eq_true, ite_false, ite_true] at * <;>
      constructor <;> linarith
  have h₁ := hA S _ z hs hm
  have h₂ := hB S _ z hs hm
  have hsum : ∑ i, z i = ((∑ i, v i) + ∑ i, w i) / 2 := by
    simp only [z, ← Finset.sum_div, Finset.sum_add_distrib]
  simp only [objective, hsum] at h₁ h₂
  have hnorm := frobSq_midpoint A B
  change 4 * frobSq S + _ = _ at hnorm
  have hn : ‖pack (A - B)‖ = 0 := by
    nlinarith [norm_pack (A - B), sq_nonneg ‖pack (A - B)‖]
  exact sub_eq_zero.mp (congrArg unpack (norm_eq_zero.mp hn))

/-- Two observed pairs in the plane: the negative pair has difference `(1,0)` and the positive
pair has difference `(1,1)`. Both have the origin as their second endpoint. -/
def planeSample : Fin 2 → Pair 2 :=
  ![⟨![1, 0], 0, false⟩, ⟨![1, 1], 0, true⟩]

/-- A positive multiple of the self-outer product of `(2,-1)`, used as a competitor, not as an
asserted optimizer. -/
noncomputable def competitor : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 / 3 : ℝ) • vecMulVec ![2, -1] ![2, -1]

private theorem scores_plane (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (planeSample 0).score M = M 0 0 ∧
    (planeSample 1).score M = M 0 0 + M 0 1 + M 1 0 + M 1 1 := by
  simp [planeSample, Pair.score, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_assoc]

private theorem margins_plane (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (z : Fin 2 → ℝ) :
    Margins planeSample M γ z ↔ 0 ≤ z 0 ∧ 0 ≤ z 1 ∧
      γ + 1 - z 0 ≤ M 0 0 ∧ M 0 0 + M 0 1 + M 1 0 + M 1 1 ≤ γ - 1 + z 1 := by
  obtain ⟨h0, h1⟩ := scores_plane M
  simp only [Margins, Fin.forall_fin_two, h0, h1, show (planeSample 0).positive = false by rfl,
    show (planeSample 1).positive = true by rfl, Bool.false_eq_true, ite_false, ite_true]
  tauto

/-- With negative difference `(1,0)` and positive difference `(1,1)`, the matrix
`(2/3)(2,-1)(2,-1)ᵀ` is positive semidefinite and feasible at threshold `5/3` with zero slacks.
At slack price six its squared Frobenius norm plus the slack penalty is `100/9`. -/
theorem competitor_certificate : competitor.PosSemidef ∧ Margins planeSample competitor (5/3) 0 ∧
    objective 6 competitor (0 : Fin 2 → ℝ) = 100/9 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := Matrix.posSemidef_vecMulVec_self_star (![2, -1] : Fin 2 → ℝ)
    exact (show (vecMulVec (![2, -1] : Fin 2 → ℝ) ![2,-1]).PosSemidef by simpa using h).smul
      (by norm_num : 0 ≤ (2/3 : ℝ))
  · rw [margins_plane]
    norm_num [competitor, Matrix.vecMulVec]
  · norm_num [objective, frobSq, Fin.sum_univ_two, competitor, Matrix.vecMulVec]

/-- For the negative `(1,0)` and positive `(1,1)` differences, every positive semidefinite
matrix in their self-outer-product span satisfying the margins costs at least 12 at price six. -/
theorem span_cost_lower_bound (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (z : Fin 2 → ℝ)
    (hp : M.PosSemidef) (hm : Margins planeSample M γ z)
    (hs : M ∈ Submodule.span ℝ (Set.range fun i => (planeSample i).outer)) :
    12 ≤ objective 6 M z := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hs
  have off : M 0 1 = M 1 1 := by
    rw [← hc]; simp [Fin.sum_univ_two, planeSample, Pair.outer, Matrix.vecMulVec]
  have hs' := (Matrix.isHermitian_iff_isSymm.mp hp.isHermitian).apply 0 1
  obtain ⟨_, _, hn, hi⟩ := (margins_plane ..).1 hm
  have hd : 0 ≤ M 1 1 := hp.diag_nonneg
  have hf : 0 ≤ frobSq M := norm_pack M ▸ sq_nonneg _
  simp only [objective, Fin.sum_univ_two]
  linarith

private abbrev PlaneParams := Matrix (Fin 2) (Fin 2) ℝ × ℝ × (Fin 2 → ℝ)

private def planeCost (x : PlaneParams) : ℝ := objective 6 x.1 x.2.2

private def sublevel : Set PlaneParams := {x | x.1.PosSemidef ∧
  Margins planeSample x.1 x.2.1 x.2.2 ∧ planeCost x ≤ 12}

private theorem continuous_planeCost : Continuous planeCost := by
  unfold planeCost objective frobSq
  fun_prop

private theorem closed_sublevel : IsClosed sublevel := by
  have ps : IsClosed {x : PlaneParams | x.1.PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage continuous_fst
  have z0 : IsClosed {x : PlaneParams | 0 ≤ x.2.2 0} := isClosed_le (by fun_prop) (by fun_prop)
  have z1 : IsClosed {x : PlaneParams | 0 ≤ x.2.2 1} := isClosed_le (by fun_prop) (by fun_prop)
  have hn : IsClosed {x : PlaneParams | x.2.1 + 1 - x.2.2 0 ≤ x.1 0 0} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hp : IsClosed {x : PlaneParams | x.1 0 0 + x.1 0 1 + x.1 1 0 + x.1 1 1 ≤
      x.2.1 - 1 + x.2.2 1} := isClosed_le (by fun_prop) (by fun_prop)
  simp only [sublevel, margins_plane]
  exact ps.inter ((z0.inter (z1.inter (hn.inter hp))).inter
    (isClosed_le continuous_planeCost (continuous_const (y := 12))))

private theorem compact_sublevel : IsCompact sublevel := by
  let I := Set.Icc (-25 : ℝ) 25
  let V := Set.univ.pi fun _ : Fin 2 => I
  let B := Set.univ.pi fun _ : Fin 2 => V
  have vi : IsCompact V := isCompact_univ_pi fun _ => isCompact_Icc
  have bi : IsCompact B := isCompact_univ_pi fun _ => vi
  refine (bi.prod ((show IsCompact I from isCompact_Icc).prod vi)).of_isClosed_subset
    closed_sublevel ?_
  rintro ⟨M, γ, z⟩ ⟨_, hm, hc⟩
  obtain ⟨z0, z1, hn, hp⟩ := (margins_plane M γ z).1 hm
  change objective 6 M z ≤ 12 at hc
  simp only [objective, frobSq, Fin.sum_univ_two] at hc
  have e (i j : Fin 2) : -4 ≤ M i j ∧ M i j ≤ 4 := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;>
      nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  have zs : z 0 + z 1 ≤ 2 := by
    nlinarith [sq_nonneg (M 0 0), sq_nonneg (M 0 1), sq_nonneg (M 1 0), sq_nonneg (M 1 1)]
  refine ⟨fun i _ j _ => ⟨by linarith [(e i j).1], by linarith [(e i j).2]⟩, ?_, ?_⟩
  · change -25 ≤ γ ∧ γ ≤ 25
    constructor <;> linarith [(e 0 0).1, (e 0 1).1, (e 1 0).1, (e 1 1).1, (e 0 0).2]
  · intro i _
    change -25 ≤ z i ∧ z i ≤ 25
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> constructor <;> linarith

/-- With negative difference `(1,0)`, positive difference `(1,1)`, and price six, no global
minimizer of the positive semidefinite margin problem lies in the sampled outer-product span. -/
theorem not_mem_span_of_plane_minimum (M : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ)
    {γ : ℝ} (hp : M.PosSemidef) (hm : Margins planeSample M γ z)
    (least : ∀ (S : Matrix (Fin 2) (Fin 2) ℝ) δ w, S.PosSemidef → Margins planeSample S δ w →
      objective 6 M z ≤ objective 6 S w) :
    M ∉ Submodule.span ℝ (Set.range fun i => (planeSample i).outer) := by
  intro hs
  obtain ⟨cp, cm, cc⟩ := competitor_certificate
  have h := least competitor _ _ cp cm
  linarith [span_cost_lower_bound M γ z hp hm hs]

/-- With negative difference `(1,0)`, positive difference `(1,1)`, and price six, a positive
semidefinite global minimizer with a free threshold and nonnegative margin slacks exists outside
the span of the two sampled self-outer products. -/
theorem attained_psd_outside_span :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (γ : ℝ) (z : Fin 2 → ℝ),
      M.PosSemidef ∧ Margins planeSample M γ z ∧
      (∀ (S : Matrix (Fin 2) (Fin 2) ℝ) δ w, S.PosSemidef → Margins planeSample S δ w →
        objective 6 M z ≤ objective 6 S w) ∧
      M ∉ Submodule.span ℝ (Set.range fun i => (planeSample i).outer) := by
  have h0 : (0, 0, fun _ => 1) ∈ sublevel := by
    refine ⟨Matrix.PosSemidef.zero, (margins_plane ..).2 ?_, ?_⟩
    · norm_num
    · norm_num [planeCost, objective, frobSq, Fin.sum_univ_two]
  obtain ⟨⟨M, γ, z⟩, hx, hmin⟩ := compact_sublevel.exists_isMinOn ⟨_, h0⟩
    continuous_planeCost.continuousOn
  obtain ⟨hp, hm, hc⟩ := hx
  have least (S : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (w : Fin 2 → ℝ) (hs : S.PosSemidef)
      (hw : Margins planeSample S δ w) : objective 6 M z ≤ objective 6 S w := by
    by_cases h : objective 6 S w ≤ 12
    · have hy : (S, δ, w) ∈ sublevel := ⟨hs, hw, h⟩
      change planeCost (M, γ, z) ≤ planeCost (S, δ, w)
      exact hmin hy
    · exact le_trans (show objective 6 M z ≤ 12 from hc) (le_of_not_ge h)
  exact ⟨M, γ, z, hp, hm, least, not_mem_span_of_plane_minimum M z hp hm least⟩

end PairwiseMetric
