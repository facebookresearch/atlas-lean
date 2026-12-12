/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Equilibrium abundances in random Lotka–Volterra systems

The non-invasible equilibria are the fixed points of the positive part of an affine map.
Taking the positive part is nonexpansive in Euclidean norm, so the spectral-norm bound gives
existence and uniqueness even at the boundary of the positive orthant. The scalar laws below
use independent growth and noise, before rectification and rescaling.
-/

@[expose] public section

noncomputable section

namespace LotkaVolterraAbundance

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator

variable {n : ℕ}

/-- For a real interaction matrix `A`, intrinsic growth vector `r` and abundance vector `x`
with `n` coordinates, the Lotka–Volterra velocity has entries `xᵢ (rᵢ + (Ax)ᵢ − xᵢ)`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (1). -/
def velocity (A : Matrix (Fin n) (Fin n) ℝ) (r x : Fin n → ℝ) : Fin n → ℝ :=
  MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra.lvField r (A - 1) x

/-- For any real interaction matrix `A`, growth vector `r`, abundance vector `x` and
coordinate `i`, the generalized field with interaction `A − I` has velocity
`xᵢ (rᵢ + (Ax)ᵢ − xᵢ)`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (1). -/
theorem velocity_apply (A : Matrix (Fin n) (Fin n) ℝ) (r x : Fin n → ℝ) (i : Fin n) :
    velocity A r x i = x i * (r i + (A *ᵥ x) i - x i) := by
  change x i * (r i + ((A - 1) *ᵥ x) i) = _
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, add_sub_assoc]

/-- For real `A`, `r` and `x` of dimension `n`, a non-invasible equilibrium has `xᵢ ≥ 0`,
nonnegative slack `wᵢ = xᵢ − (rᵢ + (Ax)ᵢ)` and `xᵢ wᵢ = 0` at every coordinate.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (2). -/
def IsEquilibrium (A : Matrix (Fin n) (Fin n) ℝ) (r x : Fin n → ℝ) : Prop :=
  ∀ i, 0 ≤ x i ∧ 0 ≤ x i - (r i + (A *ᵥ x) i) ∧ x i * (x i - (r i + (A *ᵥ x) i)) = 0

private theorem complementarity_iff {u t : ℝ} :
    (0 ≤ u ∧ 0 ≤ u - t ∧ u * (u - t) = 0) ↔ u = max t 0 := by
  constructor
  · rintro ⟨hu, hw, h⟩
    rcases mul_eq_zero.mp h with h | h
    · subst u
      exact (max_eq_right (by linarith)).symm
    · have hut : u = t := sub_eq_zero.mp h
      subst t
      exact (max_eq_left hu).symm
  · rintro rfl
    rcases le_total t 0 with h | h <;> simp [h]

/-- For any finite real interaction matrix `A` and real vectors `r,x`, non-invasibility
and complementarity are equivalent to the coordinatewise fixed point `x = (r + Ax)₊`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (2) and §3.3;
the equivalence in the abundance variable is derived here. -/
theorem isEquilibrium_iff_fixedPoint (A : Matrix (Fin n) (Fin n) ℝ) (r x : Fin n → ℝ) :
    IsEquilibrium A r x ↔ ∀ i, x i = max (r i + (A *ᵥ x) i) 0 :=
  forall_congr' fun _ => complementarity_iff

/-- For any real interaction matrix and growth vector, every non-invasible equilibrium
has zero Lotka–Volterra velocity, including at its vanishing coordinates.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (1)–(2). -/
theorem IsEquilibrium.velocity_eq_zero {A : Matrix (Fin n) (Fin n) ℝ} {r x : Fin n → ℝ}
    (h : IsEquilibrium A r x) : velocity A r x = 0 := by
  funext i
  change velocity A r x i = 0
  rw [velocity_apply, ← neg_sub (x i), mul_neg, (h i).2.2, neg_zero]

/-- For every finite real interaction matrix `A` of Euclidean operator norm strictly below one
and every real growth vector `r`, the non-invasible equilibrium exists and is unique.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, §3.3, Proposition 3;
the fixed-point proof is derived here and does not require growth to be nonnegative. -/
theorem existsUnique_equilibrium (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ)
    (hA : ‖A‖ < 1) : ∃! x, IsEquilibrium A r x := by
  let L := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A
  let F (u : EuclideanSpace ℝ (Fin n)) := (WithLp.toLp 2 r + L u)⁺
  have hF : ContractingWith ‖A‖₊ F := by
    refine ⟨hA, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    calc
      dist (F u) (F v) ≤ dist (WithLp.toLp 2 r + L u) (WithLp.toLp 2 r + L v) := by
        simpa only [NNReal.coe_one, one_mul] using lipschitzWith_posPart.dist_le_mul
          (WithLp.toLp 2 r + L u) (WithLp.toLp 2 r + L v)
      _ ≤ _ := by
        rw [dist_add_left]
        exact L.lipschitzWith.dist_le_mul u v
  have hfix (x : Fin n → ℝ) : IsEquilibrium A r x ↔ Function.IsFixedPt F (WithLp.toLp 2 x) := by
    rw [isEquilibrium_iff_fixedPoint]
    constructor
    · intro h
      exact congrArg (WithLp.toLp 2) (funext fun i => (h i).symm)
    · intro h i
      exact (congrArg (fun u : EuclideanSpace ℝ (Fin n) => u i) h).symm
  refine ⟨(hF.fixedPoint F).ofLp, (hfix _).2 hF.fixedPoint_isFixedPt, ?_⟩
  exact fun x hx => congrArg WithLp.ofLp (hF.fixedPoint_unique ((hfix x).1 hx))

/-- For real `A,r`, take the unique non-invasible equilibrium when `‖A‖₂ < 1` and the
zero vector otherwise, including equality at one; the latter is a convention, not a claim
of non-invasibility outside the norm bound.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Theorems 1(ii) and 2(ii). -/
def equilibrium (A : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) : Fin n → ℝ :=
  if h : ‖A‖ < 1 then (existsUnique_equilibrium A r h).exists.choose else 0

/-- For `‖A‖₂ < 1` and arbitrary real `r`, a vector `x` solves the complementarity problem
if and only if it equals the equilibrium selected for that matrix and growth vector.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, §3.3, Proposition 3. -/
theorem isEquilibrium_iff_eq {A : Matrix (Fin n) (Fin n) ℝ} {r x : Fin n → ℝ}
    (hA : ‖A‖ < 1) : IsEquilibrium A r x ↔ x = equilibrium A r := by
  rw [equilibrium, dite_eq_left hA]
  have h := existsUnique_equilibrium A r hA
  exact ⟨fun hx => h.unique hx h.exists.choose_spec, fun hx => hx ▸ h.exists.choose_spec⟩

/-- For a growth law `μ` on the real line and a real noise coefficient `s`, this is the law
of `sZ + R`, with `Z` standard normal and `R` independently distributed according to `μ`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (5) and (8). -/
def inputLaw (μ : ProbabilityMeasure ℝ) (s : ℝ) : ProbabilityMeasure ℝ :=
  (μ.prod ⟨gaussianReal 0 1, inferInstance⟩).map fun p => s * p.2 + p.1

/-- For a real growth law `μ`, noise coefficient `s` and measurable set `S`, the mass of `S`
under the input law is the mixture over `r ∼ μ` of the `N(r,s²)` masses of `S`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, (5)–(6); derived here
by conditioning on the growth rate. -/
theorem inputLaw_apply (μ : ProbabilityMeasure ℝ) (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (inputLaw μ s : Measure ℝ) S =
      ∫⁻ r, gaussianReal r (NNReal.mk (s ^ 2) (sq_nonneg s)) S ∂(μ : Measure ℝ) := by
  change (((μ : Measure ℝ).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => s * p.2 + p.1)) S = _
  have hm : Measurable (fun p : ℝ × ℝ => s * p.2 + p.1) := by fun_prop
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS)]
  apply lintegral_congr
  intro r
  have h : (gaussianReal 0 1).map (fun z => s * z + r) =
      gaussianReal r (NNReal.mk (s ^ 2) (sq_nonneg s)) := by
    rw [show (fun z : ℝ => s * z + r) = (· + r) ∘ (s * ·) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
  rw [← h, Measure.map_apply (by fun_prop) hS]
  rfl

/-- For any scalar input law `ν` and real scale `a`, the abundance law is its image under
`y ↦ a max(y,0)`. For positive `a`, nonpositive inputs are sent to extinction at zero.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (6) and (9). -/
def abundanceLaw (ν : ProbabilityMeasure ℝ) (a : ℝ) : ProbabilityMeasure ℝ :=
  ν.map fun y => a * max y 0

private theorem positive_preimage {a : ℝ} (ha : 0 < a) :
    (fun y : ℝ => a * max y 0) ⁻¹' Set.Ioi 0 = Set.Ioi 0 := by
  ext y
  simp [Set.mem_Ioi, mul_pos_iff_of_pos_left ha]

/-- For a positive scale `a` and any real input law `ν`, the mass of the abundance law on
`(0,∞)` is precisely the input mass of `(0,∞)`, not a conditional probability.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (5c), (6) and Remark 4;
the mass identity is derived here. -/
theorem abundanceLaw_mass_pos (ν : ProbabilityMeasure ℝ) {a : ℝ} (ha : 0 < a) :
    (abundanceLaw ν a : Measure ℝ) (Set.Ioi 0) = (ν : Measure ℝ) (Set.Ioi 0) := by
  rw [abundanceLaw, ProbabilityMeasure.toMeasure_map, Measure.map_apply (by fun_prop)
    measurableSet_Ioi, positive_preimage ha]

/-- For a positive scale `a` and a real input law `ν`, restricting the abundance law to
`(0,∞)` gives the image of the unnormalized positive restriction of `ν` under `y ↦ ay`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equation (6) and Remark 4;
the restricted-law identity is derived here. -/
theorem abundanceLaw_restrict_pos (ν : ProbabilityMeasure ℝ) {a : ℝ} (ha : 0 < a) :
    (abundanceLaw ν a : Measure ℝ).restrict (Set.Ioi 0) =
      ((ν : Measure ℝ).restrict (Set.Ioi 0)).map (a * ·) := by
  rw [abundanceLaw, ProbabilityMeasure.toMeasure_map,
    Measure.restrict_map (by fun_prop) measurableSet_Ioi, positive_preimage ha]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (μ := (ν : Measure ℝ)) measurableSet_Ioi] with y hy
  exact congrArg (a * ·) (max_eq_left (le_of_lt hy))

/-- For a real growth law `μ` and real `κ`, the GOE parameter triple obeys `δ > 1/√2`, `s > 0`,
`0 < γ < 1`, `κ = δ + γ/δ`, `s² = E[(Y₊)²]/δ²` and `γ = P(Y > 0)`, for
`Y = sZ + R` with independent `Z ∼ N(0,1)` and `R ∼ μ`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Theorem 1(i), equations (5a–c). -/
def IsGOETriple (μ : ProbabilityMeasure ℝ) (κ δ s γ : ℝ) : Prop :=
  let ν : Measure ℝ := inputLaw μ s
  1 / Real.sqrt 2 < δ ∧ 0 < s ∧ γ ∈ Set.Ioo 0 1 ∧ κ = δ + γ / δ ∧
    s ^ 2 = 1 / δ ^ 2 * ∫ y, (max y 0) ^ 2 ∂ν ∧ γ = ν.real (Set.Ioi 0)

/-- For a real growth law `μ` and real `c,κ`, the Wishart triple obeys `δ > √(c/2)`, `s > 0`,
`0 < γ < 1`, `κ = (δ + cγ)(1 + 1/δ)`, `s² = c E[(Y₊)²]/δ²`, and `γ = P(Y > 0)`,
where `Y = sZ + R` with independent `Z ∼ N(0,1)` and `R ∼ μ`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, Theorem 2(i), equations (8a–c). -/
def IsWishartTriple (μ : ProbabilityMeasure ℝ) (c κ δ s γ : ℝ) : Prop :=
  let ν : Measure ℝ := inputLaw μ s
  Real.sqrt (c / 2) < δ ∧ 0 < s ∧ γ ∈ Set.Ioo 0 1 ∧ κ = (δ + c * γ) * (1 + 1 / δ) ∧
    s ^ 2 = c / δ ^ 2 * ∫ y, (max y 0) ^ 2 ∂ν ∧ γ = ν.real (Set.Ioi 0)

/-- For any real growth law and admissible GOE solution `(δ,s,γ)` of (5a–c), the abundance
scale `1 + γ/δ²` equals `κ/δ`.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (5a) and (6);
the identity is derived here. -/
theorem IsGOETriple.scale_eq {μ : ProbabilityMeasure ℝ} {κ δ s γ : ℝ} (h : IsGOETriple μ κ δ s γ) :
    1 + γ / δ ^ 2 = κ / δ := by
  have hδ : 0 < δ := lt_trans (by positivity) h.1
  rw [h.2.2.2.1, add_div, div_self hδ.ne', div_div, pow_two]

/-- For any real growth law and admissible solution `(δ,s,γ)` of the GOE equations (5a–c),
the law of `(1 + γ/δ²)(sZ + R)₊` has mass exactly `γ` on the positive half-line.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (5c) and (6);
this asserts a property of the limiting law, not convergence of survival counts. -/
theorem IsGOETriple.positive_mass {μ : ProbabilityMeasure ℝ} {κ δ s γ : ℝ}
    (h : IsGOETriple μ κ δ s γ) :
    (abundanceLaw (inputLaw μ s) (1 + γ / δ ^ 2) : Measure ℝ).real (Set.Ioi 0) = γ := by
  have hγ : 0 < γ := h.2.2.1.1
  exact (congrArg ENNReal.toReal (abundanceLaw_mass_pos (inputLaw μ s)
    (show 0 < 1 + γ / δ ^ 2 by positivity))).trans h.2.2.2.2.2.symm

/-- For any real growth law and admissible solution `(δ,s,γ)` of the Wishart equations (8a–c),
the law of `(1 + 1/δ)(sZ + R)₊` has mass exactly `γ` on the positive half-line.
Sources: Akjouj, Hachem, Maïda and Najim, arXiv:2302.07820v2, equations (8c) and (9);
the mass identity is derived here. -/
theorem IsWishartTriple.positive_mass {μ : ProbabilityMeasure ℝ} {c κ δ s γ : ℝ}
    (h : IsWishartTriple μ c κ δ s γ) :
    (abundanceLaw (inputLaw μ s) (1 + 1 / δ) : Measure ℝ).real (Set.Ioi 0) = γ := by
  have hδ : 0 < δ := (Real.sqrt_nonneg _).trans_lt h.1
  exact (congrArg ENNReal.toReal (abundanceLaw_mass_pos (inputLaw μ s)
    (show 0 < 1 + 1 / δ by positivity))).trans h.2.2.2.2.2.symm

end LotkaVolterraAbundance
