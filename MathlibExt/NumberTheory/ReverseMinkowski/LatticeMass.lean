/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.ComputerScience.ShiftedGaussianMass

/-!
# Gaussian mass of lattices

For a discrete `ℤ`-submodule `L` of a finite-dimensional real inner product space `E` (a lattice,
not necessarily of full rank) and `s > 0`, this file studies the Gaussian mass
`latticeMass s L = ∑_{y ∈ L} exp (-π ‖y‖² / s²)`.

## Main results

* `summable_gaussWeight`: the Gaussian weights of a discrete `ℤ`-submodule are summable.
* `one_le_latticeMass`: `1 ≤ ρ_s(L)`.
* `tsum_gaussWeight_sub_le`: the shifted mass `ρ_s(L - c)` is at most `ρ_s(L)`.
* `latticeMass_le_mul_quotLattice`: for a primitive sublattice `L'` of `L`,
  `ρ_s(L) ≤ ρ_s(L') ρ_s(L / L')`.
* `latticeMass_orthogonal_sup`: the mass of an orthogonal sum is the product of the masses.
* `latticeMass_map_smul`, `latticeMass_le_map_smul`: scaling a lattice by `c` is the same as
  dividing the parameter by `c`; scaling by `0 < c ≤ 1` increases the mass.
* `latticeMass_map_linearIsometryEquiv`, `latticeMass_comap_subtype`: the mass is invariant under
  linear isometry equivalences and under moving a lattice into a subspace containing it.
* `latticeMass_eq_tsum`, `latticeMass_euclideanSpace_eq`: `latticeMass` unfolds to the sum
  `∑' y : L, exp (-π ‖y‖² / s²)`.

## References

* O. Regev, N. Stephens-Davidowitz, *A reverse Minkowski theorem*, Annals of Mathematics 199(1),
  2024 (arXiv:1611.05979), Section 2.1, Claim 2.2 and Lemma 2.3.
* W. Banaszczyk, *New bounds in some transference theorems in the geometry of numbers*,
  Mathematische Annalen 296, 1993.
-/

@[expose] public section

namespace MathlibExt.GeometryOfNumbers

set_option autoImplicit false

open Module Real
open scoped RealInnerProductSpace

section Norm

variable {E : Type*} [NormedAddCommGroup E]

/-! ### The Gaussian weight -/

/-- The Gaussian weight is positive. -/
theorem gaussWeight_pos (s : ℝ) (x : E) : 0 < gaussWeight s x :=
  Real.exp_pos _

/-- The Gaussian weight is nonnegative. -/
theorem gaussWeight_nonneg (s : ℝ) (x : E) : 0 ≤ gaussWeight s x :=
  (gaussWeight_pos s x).le

/-- The Gaussian weight of the origin is `1`. -/
@[simp]
theorem gaussWeight_zero (s : ℝ) : gaussWeight s (0 : E) = 1 := by
  simp [gaussWeight]

/-- The Gaussian weight is monotone in the parameter: if `0 < s ≤ s'`, then
`gaussWeight s x ≤ gaussWeight s' x`. -/
theorem gaussWeight_le_gaussWeight_of_le {s s' : ℝ} (hs : 0 < s) (hss' : s ≤ s') (x : E) :
    gaussWeight s x ≤ gaussWeight s' x := by
  unfold gaussWeight
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ π * ‖x‖ ^ 2 := by positivity
  have h2 : s ^ 2 ≤ s' ^ 2 := pow_le_pow_left₀ hs.le hss' 2
  have h3 : π * ‖x‖ ^ 2 / s' ^ 2 ≤ π * ‖x‖ ^ 2 / s ^ 2 :=
    div_le_div_of_nonneg_left h1 (by positivity) h2
  have h4 : ∀ t : ℝ, -π * ‖x‖ ^ 2 / t = -(π * ‖x‖ ^ 2 / t) := fun t => by ring
  rw [h4, h4]
  exact neg_le_neg h3

/-! ### Basic properties of the lattice mass -/

/-- The lattice mass is nonnegative. -/
theorem latticeMass_nonneg (s : ℝ) (L : Submodule ℤ E) : 0 ≤ latticeMass s L :=
  tsum_nonneg fun _ => gaussWeight_nonneg _ _

/-- **Unfolding the lattice mass.** `latticeMass s L = ∑' y : L, exp (-π ‖y‖² / s²)`, where `‖y‖`
is the norm of `y` as an element of `L`. -/
theorem latticeMass_eq_tsum (s : ℝ) (L : Submodule ℤ E) :
    latticeMass s L = ∑' y : L, rexp (-π * ‖y‖ ^ 2 / s ^ 2) :=
  rfl

/-- The trivial lattice has mass `1`. -/
theorem latticeMass_bot (s : ℝ) : latticeMass s (⊥ : Submodule ℤ E) = 1 := by
  unfold latticeMass
  rw [tsum_eq_single 0 fun b hb => absurd (Subsingleton.elim b 0) hb]
  simp

end Norm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Pythagorean factorization.** If `x` and `y` are orthogonal, then
`gaussWeight s (x + y) = gaussWeight s x * gaussWeight s y`. -/
theorem gaussWeight_add_of_inner_eq_zero (s : ℝ) {x y : E} (h : ⟪x, y⟫ = 0) :
    gaussWeight s (x + y) = gaussWeight s x * gaussWeight s y := by
  simp only [gaussWeight, ← Real.exp_add]
  rw [norm_add_sq_real, h]
  congr 1
  ring

/-- Scaling a vector by `c` is the same as dividing the parameter by `c`:
`gaussWeight s (c • x) = gaussWeight (s / c) x`. -/
theorem gaussWeight_smul (s c : ℝ) (x : E) : gaussWeight s (c • x) = gaussWeight (s / c) x := by
  simp only [gaussWeight, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  rw [div_div_eq_mul_div]
  congr 1
  ring

/-- **Agreement with the Gaussian mass of the reverse Minkowski statement.** For a
`ℤ`-submodule `ℒ` of `ℝⁿ`, `latticeMass s ℒ` is the sum `∑' y : ℒ, exp (-π ‖y‖² / s²)`. -/
theorem latticeMass_euclideanSpace_eq {n : ℕ} (s : ℝ)
    (ℒ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    latticeMass s ℒ = ∑' y : ℒ, rexp (- π * ‖y‖ ^ 2 / s ^ 2) :=
  latticeMass_eq_tsum s ℒ

/-- **Invariance under linear isometries.** For a linear isometry equivalence `e : E ≃ₗᵢ[ℝ] F`,
the image of `L` under `e` has the same mass as `L`. -/
theorem latticeMass_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (s : ℝ) (L : Submodule ℤ E) :
    latticeMass s (L.map (e.toLinearMap.restrictScalars ℤ)) = latticeMass s L := by
  have hf : Function.Injective (e.toLinearMap.restrictScalars ℤ) := e.injective
  unfold latticeMass
  rw [← (Submodule.equivMapOfInjective _ hf L).toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  change gaussWeight s (e (y : E)) = gaussWeight s (y : E)
  simp only [gaussWeight, LinearIsometryEquiv.norm_map]

/-- **Invariance under restriction to a subspace.** If `L` lies in the subspace `W`, then `L`
viewed as a `ℤ`-submodule of `W` has the same mass as `L`. -/
theorem latticeMass_comap_subtype (s : ℝ) {L : Submodule ℤ E} {W : Submodule ℝ E}
    (hL : L ≤ W.restrictScalars ℤ) :
    latticeMass s (L.comap (W.subtype.restrictScalars ℤ)) = latticeMass s L := by
  unfold latticeMass
  rw [← (Submodule.comapSubtypeEquivOfLe (p := L) (q := W.restrictScalars ℤ) hL).toEquiv.tsum_eq]
  rfl

/-- **Scaling a lattice.** For `c ≠ 0`, the mass of `c • L` with parameter `s` equals the mass of
`L` with parameter `s / c`. -/
theorem latticeMass_map_smul (s : ℝ) {c : ℝ} (hc : c ≠ 0) (L : Submodule ℤ E) :
    latticeMass s (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) =
      latticeMass (s / c) L := by
  have hf : Function.Injective ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ) :=
    fun x y h => by
      have h' : c • x = c • y := h
      exact smul_right_injective E hc h'
  unfold latticeMass
  rw [← (Submodule.equivMapOfInjective _ hf L).toEquiv.tsum_eq]
  refine tsum_congr fun y => ?_
  change gaussWeight s (c • (y : E)) = gaussWeight (s / c) (y : E)
  exact gaussWeight_smul s c _

/-! ### Summability and the shift bound -/

private lemma summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal h).congr fun i => ENNReal.toReal_ofReal (hf i)

variable [FiniteDimensional ℝ E]

/-- **Summability of the Gaussian weights.** For every discrete `ℤ`-submodule `L` of a
finite-dimensional real inner product space (of any rank) and every `s > 0`, the family
`y ↦ exp (-π ‖y‖² / s²)` over `L` is summable. -/
theorem summable_gaussWeight (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    Summable fun y : L ↦ gaussWeight s (y : E) := by
  let V := Submodule.span ℝ (L : Set E)
  let M : Submodule ℤ V := ZLattice.comap ℝ L V.subtype
  have : DiscreteTopology M :=
    ZLattice.comap_discreteTopology _ _ (by fun_prop) Subtype.val_injective
  have : IsZLattice ℝ M :=
    ⟨Submodule.map_injective_of_injective V.subtype_injective (by simp [V, M])⟩
  let e : M ≃ₗ[ℤ] L :=
    Submodule.comapSubtypeEquivOfLe (p := L) (q := V.restrictScalars ℤ) Submodule.subset_span
  have hM : ∑' z : M, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 (z : V))
      ≠ ⊤ :=
    (Cslib.Crypto.DiscreteGaussian.discreteGaussian_exists M s hs 0).2.1
  have hfun : ∀ x : V, Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 x =
      gaussWeight s (x : E) := fun x => by
    simp [Cslib.Crypto.DiscreteGaussian.gaussianFunction, gaussWeight]
  simp only [hfun] at hM
  have hsM : Summable fun z : M ↦ gaussWeight s ((z : V) : E) :=
    summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _) hM
  exact (e.toEquiv.summable_iff (f := fun y : L ↦ gaussWeight s (y : E))).mp hsM

/-- The lattice mass is at least `1`: `1 ≤ latticeMass s L` for discrete `L` and `s > 0`. -/
theorem one_le_latticeMass (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    1 ≤ latticeMass s L := by
  have h := (summable_gaussWeight L hs).le_tsum (0 : L) fun j _ => gaussWeight_nonneg s _
  have h0 : gaussWeight s ((0 : L) : E) = 1 := by simp
  unfold latticeMass
  rw [← h0]
  exact h

/-- The lattice mass is positive for discrete `L` and `s > 0`. -/
theorem latticeMass_pos (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    0 < latticeMass s L :=
  one_pos.trans_le (one_le_latticeMass L hs)

private lemma ofReal_latticeMass (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (latticeMass s L) = ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) :=
  ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) (summable_gaussWeight L hs)

private lemma tsum_ofReal_gaussWeight_sub_le (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ}
    (hs : 0 < s) (c : E) :
    ∑' y : L, ENNReal.ofReal (gaussWeight s ((y : E) - c)) ≤
      ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) := by
  have h : ∑' y : L, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s c (y : E)) ≤
      ∑' y : L, ENNReal.ofReal (Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 (y : E)) :=
    Cslib.Crypto.DiscreteGaussian.shiftedGaussianMass_le L s hs c
  have h0 : ∀ x : E, Cslib.Crypto.DiscreteGaussian.gaussianFunction s 0 x = gaussWeight s x :=
    fun x => by simp [Cslib.Crypto.DiscreteGaussian.gaussianFunction, gaussWeight]
  simp only [h0] at h
  exact h

/-- The shifted Gaussian weights `y ↦ exp (-π ‖y - c‖² / s²)` over a discrete `L` are summable. -/
theorem summable_gaussWeight_sub (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s)
    (c : E) : Summable fun y : L ↦ gaussWeight s ((y : E) - c) := by
  refine summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _)
    (ne_top_of_le_ne_top ?_ (tsum_ofReal_gaussWeight_sub_le L hs c))
  rw [← ofReal_latticeMass L hs]
  exact ENNReal.ofReal_ne_top

/-- **Shifted mass bound** (Banaszczyk; paper, Claim 2.2). For a discrete `L`, `s > 0` and any
`c`, `∑' y : L, exp (-π ‖y - c‖² / s²) ≤ latticeMass s L`. -/
theorem tsum_gaussWeight_sub_le (L : Submodule ℤ E) [DiscreteTopology L] {s : ℝ} (hs : 0 < s)
    (c : E) : ∑' y : L, gaussWeight s ((y : E) - c) ≤ latticeMass s L := by
  rw [← ENNReal.ofReal_le_ofReal_iff (latticeMass_nonneg s L), ofReal_latticeMass L hs,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _)
      (summable_gaussWeight_sub L hs c)]
  exact tsum_ofReal_gaussWeight_sub_le L hs c

/-- **Monotonicity in the parameter.** For discrete `L` and `0 < s ≤ s'`,
`latticeMass s L ≤ latticeMass s' L`. -/
theorem latticeMass_mono (L : Submodule ℤ E) [DiscreteTopology L] {s s' : ℝ} (hs : 0 < s)
    (hss' : s ≤ s') : latticeMass s L ≤ latticeMass s' L :=
  Summable.tsum_le_tsum (fun _ => gaussWeight_le_gaussWeight_of_le hs hss' _)
    (summable_gaussWeight L hs) (summable_gaussWeight L (hs.trans_le hss'))

/-- **Scaling down increases the mass.** For discrete `L`, `s > 0` and `0 < c ≤ 1`,
`latticeMass s L ≤ latticeMass s (c • L)`. -/
theorem latticeMass_le_map_smul (L : Submodule ℤ E) [DiscreteTopology L] {s c : ℝ} (hs : 0 < s)
    (hc : 0 < c) (hc1 : c ≤ 1) :
    latticeMass s L ≤ latticeMass s (L.map ((c • LinearMap.id : E →ₗ[ℝ] E).restrictScalars ℤ)) := by
  rw [latticeMass_map_smul s hc.ne' L]
  exact latticeMass_mono L hs (le_div_self hs.le hc hc1)

/-- **Sublattices have smaller mass.** If `L'` is a `ℤ`-submodule of a discrete `L` and `s > 0`,
then `latticeMass s L' ≤ latticeMass s L`. -/
theorem latticeMass_le_of_le {L L' : Submodule ℤ E} [DiscreteTopology L] (h : L' ≤ L) {s : ℝ}
    (hs : 0 < s) : latticeMass s L' ≤ latticeMass s L := by
  have := discreteTopology_of_le h
  rw [← ENNReal.ofReal_le_ofReal_iff (latticeMass_nonneg s L), ofReal_latticeMass L' hs,
    ofReal_latticeMass L hs]
  exact tsum_comp_le_tsum_of_injective (Submodule.inclusion_injective h)
    (fun y : L => ENNReal.ofReal (gaussWeight s (y : E)))

/-! ### Orthogonal sums -/

/-- **Mass of an orthogonal sum.** If `L₁` lies in a subspace `W` and `L₂` in its orthogonal
complement, both discrete, and `s > 0`, then
`latticeMass s (L₁ ⊔ L₂) = latticeMass s L₁ * latticeMass s L₂`. -/
theorem latticeMass_orthogonal_sup {L₁ L₂ : Submodule ℤ E} [DiscreteTopology L₁]
    [DiscreteTopology L₂] {W : Submodule ℝ E} (h₁ : L₁ ≤ W.restrictScalars ℤ)
    (h₂ : L₂ ≤ Wᗮ.restrictScalars ℤ) {s : ℝ} (hs : 0 < s) :
    latticeMass s (L₁ ⊔ L₂) = latticeMass s L₁ * latticeMass s L₂ := by
  have horth : ∀ a ∈ L₁, ∀ b ∈ L₂, ⟪a, b⟫ = 0 := fun a ha b hb =>
    Submodule.inner_right_of_mem_orthogonal (K := W) (h₁ ha) (h₂ hb)
  let F : L₁ × L₂ → ↥(L₁ ⊔ L₂) := fun p =>
    ⟨(p.1 : E) + p.2, Submodule.add_mem_sup p.1.2 p.2.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨a, b⟩ ⟨a', b'⟩ h
      have h' : (a : E) + b = a' + b' := congrArg Subtype.val h
      have hmem1 : (a : E) - a' ∈ W := W.sub_mem (h₁ a.2) (h₁ a'.2)
      have hmem2 : (a : E) - a' ∈ Wᗮ := by
        have he : (a : E) - a' = b' - b := by
          rw [sub_eq_sub_iff_add_eq_add, h', add_comm]
        rw [he]
        exact Wᗮ.sub_mem (h₂ b'.2) (h₂ b.2)
      have h0 : (a : E) - a' = 0 :=
        inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hmem1 hmem2)
      have ha : a = a' := Subtype.ext (sub_eq_zero.mp h0)
      subst ha
      have hb : b = b' := Subtype.ext (add_left_cancel h')
      subst hb
      rfl
    · rintro ⟨x, hx⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      exact ⟨(⟨y, hy⟩, ⟨z, hz⟩), rfl⟩
  have hfac : ∀ p : L₁ × L₂, ENNReal.ofReal (gaussWeight s ((F p : E))) =
      ENNReal.ofReal (gaussWeight s (p.1 : E)) * ENNReal.ofReal (gaussWeight s (p.2 : E)) := by
    rintro ⟨a, b⟩
    rw [← ENNReal.ofReal_mul (gaussWeight_nonneg _ _)]
    exact congrArg ENNReal.ofReal (gaussWeight_add_of_inner_eq_zero s (horth a a.2 b b.2))
  have hE : ∑' x : ↥(L₁ ⊔ L₂), ENNReal.ofReal (gaussWeight s (x : E)) =
      (∑' a : L₁, ENNReal.ofReal (gaussWeight s (a : E))) *
        ∑' b : L₂, ENNReal.ofReal (gaussWeight s (b : E)) := by
    calc ∑' x : ↥(L₁ ⊔ L₂), ENNReal.ofReal (gaussWeight s (x : E))
        = ∑' p : L₁ × L₂, ENNReal.ofReal (gaussWeight s ((F p : E))) :=
          ((Equiv.ofBijective F hF).tsum_eq
            (fun x : ↥(L₁ ⊔ L₂) => ENNReal.ofReal (gaussWeight s (x : E)))).symm
      _ = ∑' p : L₁ × L₂, ENNReal.ofReal (gaussWeight s (p.1 : E)) *
            ENNReal.ofReal (gaussWeight s (p.2 : E)) := tsum_congr hfac
      _ = ∑' a : L₁, ∑' b : L₂, ENNReal.ofReal (gaussWeight s (a : E)) *
            ENNReal.ofReal (gaussWeight s (b : E)) :=
          tsum_prod (f := fun (a : L₁) (b : L₂) =>
            ENNReal.ofReal (gaussWeight s (a : E)) * ENNReal.ofReal (gaussWeight s (b : E)))
      _ = _ := by simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have hsum : Summable fun x : ↥(L₁ ⊔ L₂) => gaussWeight s (x : E) := by
    refine summable_of_tsum_ofReal_ne_top (fun _ => gaussWeight_nonneg _ _) ?_
    rw [hE, ← ofReal_latticeMass L₁ hs, ← ofReal_latticeMass L₂ hs]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [← ofReal_latticeMass L₁ hs, ← ofReal_latticeMass L₂ hs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) hsum,
    ← ENNReal.ofReal_mul (latticeMass_nonneg s L₁)] at hE
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => gaussWeight_nonneg _ _)
    (mul_nonneg (latticeMass_nonneg s L₁) (latticeMass_nonneg s L₂))).mp hE

/-! ### Primitive sublattices and quotient lattices -/

/-- Every point of the real span of a discrete `L` lies within a fixed distance `R` of `L`. -/
private lemma exists_norm_sub_le (L : Submodule ℤ E) [DiscreteTopology L] :
    ∃ R : ℝ, ∀ w ∈ Submodule.span ℝ (L : Set E), ∃ y ∈ L, ‖w - y‖ ≤ R := by
  let V := Submodule.span ℝ (L : Set E)
  let M : Submodule ℤ V := ZLattice.comap ℝ L V.subtype
  have : DiscreteTopology M :=
    ZLattice.comap_discreteTopology _ _ (by fun_prop) Subtype.val_injective
  have : IsZLattice ℝ M :=
    ⟨Submodule.map_injective_of_injective V.subtype_injective (by simp [V, M])⟩
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Module.Free.ChooseBasisIndex ℤ M) ℝ V,
      Submodule.span ℤ (Set.range b) = M :=
    ⟨_, (Module.Free.chooseBasis ℤ M).ofZLatticeBasis_span ℝ⟩
  refine ⟨∑ i, ‖b i‖, fun w hw => ?_⟩
  have hspan : ∀ x ∈ Submodule.span ℤ (Set.range b), x ∈ M := fun x hx => by
    rwa [hb] at hx
  have hfl : ((ZSpan.floor b ⟨w, hw⟩ : V)) ∈ M := hspan _ (ZSpan.floor b ⟨w, hw⟩).2
  refine ⟨((ZSpan.floor b ⟨w, hw⟩ : V) : E), hfl, ?_⟩
  have h := ZSpan.norm_fract_le b ⟨w, hw⟩
  rw [ZSpan.fract_apply] at h
  exact h

/-- **Gaussian mass of a lattice and its quotient** (paper, Lemma 2.3). If `L'` is a primitive
sublattice of a discrete `L` and `s > 0`, then
`latticeMass s L ≤ latticeMass s L' * latticeMass s (quotLattice L L')`. -/
theorem latticeMass_le_mul_quotLattice {L L' : Submodule ℤ E} [DiscreteTopology L]
    (hp : IsPrimitive L L') {s : ℝ} (hs : 0 < s) :
    latticeMass s L ≤ latticeMass s L' * latticeMass s (quotLattice L L') := by
  have : DiscreteTopology L' := discreteTopology_of_le hp.1
  obtain ⟨R, hR⟩ := exists_norm_sub_le L'
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℝ E, Submodule.span ℝ (L' : Set E) = W := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : E →L[ℝ] E, Wᗮ.starProjection = P := ⟨_, rfl⟩
  have hQdef : quotLattice L L' = L.map (P.toLinearMap.restrictScalars ℤ) := by
    change L.map ((Submodule.span ℝ (L' : Set E))ᗮ.starProjection.toLinearMap.restrictScalars ℤ)
      = _
    rw [hW, hP]
  rw [hQdef]
  generalize hQ : L.map (P.toLinearMap.restrictScalars ℤ) = Q
  rw [hW] at hR
  have hprim : ∀ x ∈ L, x ∈ W → x ∈ L' := by
    rw [← hW]
    exact hp.2
  have hL'W : ∀ x ∈ L', x ∈ W := fun x hx => by
    rw [← hW]
    exact Submodule.subset_span hx
  -- Facts about the orthogonal projection `P` onto `Wᗮ`.
  have hPmem : ∀ x : E, P x ∈ Wᗮ := fun x => by
    rw [← hP]
    exact Wᗮ.starProjection_apply_mem x
  have hsubW : ∀ x : E, x - P x ∈ W := fun x => by
    rw [← hP]
    have h := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) x
    rwa [Submodule.orthogonal_orthogonal (K := W)] at h
  have hPW : ∀ x ∈ W, P x = 0 := fun x hx => by
    rw [← hP]
    exact (Submodule.starProjection_apply_eq_zero_iff (K := Wᗮ)).mpr
      (Submodule.le_orthogonal_orthogonal W hx)
  have hsplit : ∀ x : E, gaussWeight s x = gaussWeight s (x - P x) * gaussWeight s (P x) :=
    fun x => by
      have h := gaussWeight_add_of_inner_eq_zero s
        (Submodule.inner_right_of_mem_orthogonal (hsubW x) (hPmem x))
      rwa [sub_add_cancel] at h
  have hfib : ∀ y ∈ L, ∀ z ∈ L, P y = P z → y - z ∈ L' := fun y hy z hz h => by
    refine hprim _ (L.sub_mem hy hz) ?_
    have h' := hsubW (y - z)
    rwa [map_sub, h, sub_self, sub_zero] at h'
  -- Facts about the quotient lattice `Q`.
  have hQmem : ∀ y ∈ L, P y ∈ Q := fun y hy => by
    rw [← hQ]
    exact Submodule.mem_map.mpr ⟨y, hy, rfl⟩
  have hQ' : ∀ q ∈ Q, ∃ y ∈ L, P y = q := fun q hq => by
    rw [← hQ] at hq
    obtain ⟨y, hy, hyq⟩ := Submodule.mem_map.mp hq
    exact ⟨y, hy, hyq⟩
  -- Every point of `Q` has a lift in `L` within distance `R` of it.
  have hu : ∀ q : Q, ∃ u : L, P u = q ∧ ‖(u : E) - q‖ ≤ R := by
    intro q
    obtain ⟨t, ht, htq⟩ := hQ' q q.2
    obtain ⟨y', hy', hdist⟩ := hR (t - q) (by rw [← htq]; exact hsubW t)
    refine ⟨⟨t - y', L.sub_mem ht (hp.1 hy')⟩, ?_, ?_⟩
    · change P (t - y') = q
      rw [map_sub, hPW y' (hL'W y' hy'), sub_zero, htq]
    · change ‖t - y' - q‖ ≤ R
      rw [sub_right_comm]
      exact hdist
  choose u hPu hRu using hu
  have hu_inj : Function.Injective u := fun q₁ q₂ h =>
    Subtype.ext (by rw [← hPu q₁, ← hPu q₂, h])
  have hlow : ∀ q : Q,
      gaussWeight s (q : E) ≤ rexp (π * R ^ 2 / s ^ 2) * gaussWeight s ((u q : L) : E) := by
    intro q
    have h1 := hsplit ((u q : L) : E)
    rw [hPu q] at h1
    have hn : ‖((u q : L) : E) - q‖ ^ 2 ≤ R ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hRu q) 2
    have h2 : 1 ≤ rexp (π * R ^ 2 / s ^ 2) * gaussWeight s (((u q : L) : E) - q) := by
      rw [gaussWeight, ← Real.exp_add]
      apply Real.one_le_exp
      have h3 : π * ‖((u q : L) : E) - q‖ ^ 2 / s ^ 2 ≤ π * R ^ 2 / s ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn pi_pos.le) (sq_nonneg s)
      have h4 : π * R ^ 2 / s ^ 2 + -π * ‖((u q : L) : E) - q‖ ^ 2 / s ^ 2 =
          π * R ^ 2 / s ^ 2 - π * ‖((u q : L) : E) - q‖ ^ 2 / s ^ 2 := by ring
      rw [h4]
      linarith
    rw [h1, ← mul_assoc]
    calc gaussWeight s (q : E) = 1 * gaussWeight s (q : E) := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 (gaussWeight_nonneg _ _)
  have hQsum : Summable fun q : Q ↦ gaussWeight s (q : E) :=
    Summable.of_nonneg_of_le (fun _ => gaussWeight_nonneg _ _) hlow
      (((summable_gaussWeight L hs).comp_injective hu_inj).mul_left _)
  -- The coset decomposition of `L` along the fibers of `y ↦ P y`.
  let φ : L → Q := fun y => ⟨P y, hQmem _ y.2⟩
  have key : ∀ q : Q, ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E)) ≤
      (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
        ENNReal.ofReal (gaussWeight s (q : E)) := by
    intro q
    obtain ⟨t, ht, htq⟩ := hQ' q q.2
    have hmem : ∀ y : φ ⁻¹' {q}, ((y : L) : E) - t ∈ L' := fun y => by
      have hy : P ((y : L) : E) = q := congrArg Subtype.val (show φ y = q from y.2)
      exact hfib _ (y : L).2 _ ht (hy.trans htq.symm)
    let ψ : φ ⁻¹' {q} → L' := fun y => ⟨((y : L) : E) - t, hmem y⟩
    have hψ : Function.Injective ψ := fun y₁ y₂ h => by
      have h' : ((y₁ : L) : E) - t = ((y₂ : L) : E) - t := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext (sub_left_inj.mp h'))
    have hfy : ∀ y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E)) =
        ENNReal.ofReal (gaussWeight s (((ψ y : L') : E) - ((q : E) - t))) *
          ENNReal.ofReal (gaussWeight s (q : E)) := by
      intro y
      have hy : P ((y : L) : E) = q := congrArg Subtype.val (show φ y = q from y.2)
      have he : ((ψ y : L') : E) - ((q : E) - t) = ((y : L) : E) - P ((y : L) : E) := by
        rw [hy]
        change ((y : L) : E) - t - ((q : E) - t) = ((y : L) : E) - q
        abel
      rw [he, ← ENNReal.ofReal_mul (gaussWeight_nonneg _ _), ← hy, ← hsplit]
    calc ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s ((y : L) : E))
        = ∑' y : φ ⁻¹' {q}, ENNReal.ofReal (gaussWeight s (((ψ y : L') : E) - ((q : E) - t))) *
            ENNReal.ofReal (gaussWeight s (q : E)) := tsum_congr hfy
      _ ≤ ∑' z : L', ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t))) *
            ENNReal.ofReal (gaussWeight s (q : E)) :=
          tsum_comp_le_tsum_of_injective hψ (fun z : L' =>
            ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t))) *
              ENNReal.ofReal (gaussWeight s (q : E)))
      _ = (∑' z : L', ENNReal.ofReal (gaussWeight s ((z : E) - ((q : E) - t)))) *
            ENNReal.ofReal (gaussWeight s (q : E)) := ENNReal.tsum_mul_right
      _ ≤ (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
            ENNReal.ofReal (gaussWeight s (q : E)) :=
          mul_le_mul_of_nonneg_right (tsum_ofReal_gaussWeight_sub_le L' hs _) (by positivity)
  have hmain : ∑' y : L, ENNReal.ofReal (gaussWeight s (y : E)) ≤
      (∑' z : L', ENNReal.ofReal (gaussWeight s (z : E))) *
        ∑' q : Q, ENNReal.ofReal (gaussWeight s (q : E)) := by
    rw [← tsum_fiberwise (fun y : L => ENNReal.ofReal (gaussWeight s (y : E))) φ,
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum (Pi.le_def.mpr key)
  have hQm : ENNReal.ofReal (latticeMass s Q) =
      ∑' q : Q, ENNReal.ofReal (gaussWeight s (q : E)) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => gaussWeight_nonneg _ _) hQsum
  rw [← ofReal_latticeMass L hs, ← ofReal_latticeMass L' hs, ← hQm,
    ← ENNReal.ofReal_mul (latticeMass_nonneg s L')] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (latticeMass_nonneg s L') (latticeMass_nonneg s Q))).mp hmain

end MathlibExt.GeometryOfNumbers
