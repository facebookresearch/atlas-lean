/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Padics.AxSenLemma
public import Mathlib.Analysis.Normed.Algebra.Ultra
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.MetricSpace.Completion

/-!
# The Ax–Sen–Tate theorem

Let `L` be an algebraically closed field of characteristic `0` with a nonarchimedean norm, algebraic
over a field `E`, such that every `σ ∈ Gal(L / E)` preserves the norm, and let `p` be a prime with
`‖p‖ < 1`. Every such `σ` is an isometry, so it extends to an isometry
`UniformSpace.Completion.map σ` of the completion `C` of `L`. The Ax–Sen–Tate theorem says that
the elements of `C` fixed by all these extensions are exactly the limits of elements of `E`.

The proof is the one of J.-M. Fontaine and Y. Ouyang for Proposition 4.9 and of O. Brinon and
B. Conrad for Proposition 2.1.2: approximate `x ∈ C` by `y ∈ L`; if `x` is fixed, the conjugates
`σ y` of `y` over `E` are close to `y`, and the Ax–Sen lemma
(`Valuation.exists_sub_lt_rpow_neg_mul`) gives `a ∈ E` close to `y`, hence to `x`.

## Main results

* `AxSenTate.forall_map_eq_iff_mem_closure`: `x ∈ C` is fixed by the extension of every
  `σ ∈ Gal(L / E)` if and only if `x` lies in the closure of the image of `E`.
* `AxSenTate.forall_map_eq_iff_mem_range_of_isComplete`: if the image of `E` in `L` is complete,
  the fixed elements are exactly the elements of `E`.
* `AxSenTate.forall_map_eq_iff_mem_range`: for a complete normed field `K` with `L` a normed
  `K`-algebra, `C ^ Gal(L / K) = K`.
* `AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField`: for a closed subgroup `H` of
  `Gal(L / K)`, `C ^ H` is the closure of the fixed field `L ^ H`.
* `AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist` and
  `AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField_of_isUltrametricDist`: the last two
  results with no norm hypothesis, for a complete nontrivially normed field `K` of characteristic
  `0` with an ultrametric norm and `‖p‖ < 1`, and an algebraically closed normed field `L` that is
  a normed `K`-algebra, algebraic over `K` (for instance an algebraic closure of `K` with the
  spectral norm). Their input is `AxSenTate.norm_map_eq_of_completeSpace`: every
  `σ ∈ Gal(L / K)` preserves the norm, because the norm of `L` is the spectral norm; the norm of
  `L` is ultrametric by Mathlib's `IsUltrametricDist.normedAlgebra_iff`.
* For `ℂ_p = PadicComplex p` and a finite extension `K` of `ℚ_p` in `ℚ̄_p` (including `K = ℚ_p`),
  `ℂ_p ^ Gal(ℚ̄_p / K) = K` with no hypothesis is the existing
  `PadicComplex.forall_completionGalois_eq_self_iff_mem_range`; the test file derives the cases
  `K = ℚ_p` and `K` finite also from the theorems here.

## Scope

In the general statements the invariance of the norm under `Gal(L / E)` is a hypothesis. For a
complete nontrivially normed field `K` with an ultrametric norm and a normed field `L` that is a
normed `K`-algebra, algebraic over `K`, the hypothesis is discharged: by Mathlib's
`NormedAlgebra.norm_eq_spectralNorm` (uniqueness of the extension of the norm of `K`) the norm of
`L` is the spectral norm on `L` over `K`, which every `K`-automorphism preserves
(`spectralNorm_eq_of_equiv`). This covers an algebraic closure `L` of `K` carrying the spectral
norm (`spectralNorm.normedField`, `spectralNorm.normedAlgebra`), with `C` its completion, and
`L = PadicAlgCl p` over `K = ℚ_[p]`, as the test file shows. The norm of `K` is assumed nontrivial,
as in Mathlib's uniqueness result; in characteristic `0` the hypothesis `‖p‖ < 1` makes it so
anyway, since `0 < ‖p‖ < 1`.
Fontaine–Ouyang ask Question 4.8 for a complete nonarchimedean field `K`, and Brinon–Conrad state
Proposition 2.1.2 for a `p`-adic field `K` (complete, discretely valued, of characteristic `0`,
with perfect residue field of characteristic `p`); here `K` may be any field over which `L` is
algebraic, and only `‖p‖ < 1` is used. The case of an open subgroup `H`, where
`L ^ H` is finite over `K` and so complete, is not stated separately. No action of `Gal(L / E)`
on `C` is defined: the statements speak of the extensions `UniformSpace.Completion.map σ`
directly. For `ℂ_[p]`, the action `σ • x` of `PadicComplex.mulSemiringAction` is
`Completion.map σ x` by definition.

## References

* J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft: §4.1,
  the paragraph before Question 4.8 (the action of `G_K` extends by continuity to `C`), Question
  4.8 and Proposition 4.9, (4.4) and (4.5) in characteristic `0`, p. 91, with the proof,
  pp. 91–92.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*: Proposition 2.1.2
  and its proof, p. 12 (the proof cites Ax's lemma in the form `v(x_n - y_n) ≥ n - p/(p - 1)²`).
-/

public section

open UniformSpace

open scoped NNReal

namespace AxSenTate

variable {L : Type*} [NormedField L]

/-- An element of the closure of the image of `E` in the completion `C` of `L` is fixed by the
extension `Completion.map σ` of every isometric `σ ∈ Gal(L / E)`. -/
theorem map_eq_of_mem_closure {E : Type*} [Field E] [Algebra E L] (σ : L ≃ₐ[E] L)
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) {x : Completion L}
    (hx : x ∈ closure (Set.range fun a : E => ((algebraMap E L a : L) : Completion L))) :
    Completion.map σ x = x := by
  have hc : IsClosed {y : Completion L | Completion.map σ y = y} :=
    isClosed_eq Completion.continuous_map continuous_id
  refine closure_minimal ?_ hc hx
  rintro _ ⟨a, rfl⟩
  simp only [Set.mem_ofPred_eq]
  rw [Completion.map_coe (AddMonoidHomClass.isometry_of_norm σ hσ).uniformContinuous,
    AlgEquiv.commutes]

section Main

variable [IsUltrametricDist L] [IsAlgClosed L] [CharZero L]
  {E : Type*} [Field E] [Algebra E L] [Algebra.IsAlgebraic E L]

/-- **The Ax–Sen–Tate theorem, closure form** (Fontaine–Ouyang, Proposition 4.9; Brinon–Conrad,
Proposition 2.1.2). Let `L` be an algebraically closed field of characteristic `0` with a
nonarchimedean norm, algebraic over a field `E`, such that every `σ ∈ Gal(L / E)` preserves the
norm, and let `p` be a prime with `‖p‖ < 1`. An element `x` of the completion `C` of `L` is fixed
by the extension `Completion.map σ` of every `σ ∈ Gal(L / E)` if and only if `x` lies in the
closure in `C` of the image of `E`. -/
theorem forall_map_eq_iff_mem_closure (hσ : ∀ (σ : L ≃ₐ[E] L) (x : L), ‖σ x‖ = ‖x‖) (p : ℕ)
    [hp : Fact p.Prime] (hp1 : ‖(p : L)‖ < 1) (x : Completion L) :
    (∀ σ : L ≃ₐ[E] L, Completion.map σ x = x) ↔
      x ∈ closure (Set.range fun a : E => ((algebraMap E L a : L) : Completion L)) := by
  refine ⟨fun hx => ?_, fun hx σ => map_eq_of_mem_closure σ (hσ σ) hx⟩
  have : IsAlgClosure E L := ⟨inferInstance, inferInstance⟩
  have : Normal E L := IsAlgClosure.normal E L
  set v : Valuation L ℝ≥0 := NormedField.valuation
  have hv : ∀ (σ : L ≃ₐ[E] L) (y : L), v (σ y) = v y := fun σ y => by
    simp only [v, NormedField.valuation_apply]
    exact NNReal.eq (hσ σ y)
  have hvp : v (p : L) < 1 := by
    simp only [v, NormedField.valuation_apply]
    exact_mod_cast hp1
  set M : ℝ := ((v (p : L) ^ (-((p : ℝ) / ((p : ℝ) - 1) ^ 2)) : ℝ≥0) : ℝ) with hM
  have hM0 : 0 ≤ M := NNReal.coe_nonneg _
  rw [Metric.mem_closure_iff]
  intro ε hε
  set δ : ℝ := ε / (1 + 2 * M) with hδ
  have hden : 0 < 1 + 2 * M := by linarith
  have hδ0 : 0 < δ := div_pos hε hden
  obtain ⟨y, hy⟩ := Completion.denseRange_coe.exists_dist_lt x hδ0
  set r : ℝ≥0 := ⟨2 * δ, by linarith⟩ with hr
  have hrr : (r : ℝ) = 2 * δ := rfl
  -- every conjugate of `y` over `E` is within `2 δ` of `y`
  have hconj : ∀ z : L, Polynomial.aeval z (minpoly E y) = 0 → v (z - y) ≤ r := by
    intro z hz
    obtain ⟨τ, hτ⟩ := minpoly.exists_algEquiv_of_root (Algebra.IsAlgebraic.isAlgebraic y) hz
    have hzτ : z = τ.symm y := by rw [← hτ, AlgEquiv.symm_apply_apply]
    have hiso := AddMonoidHomClass.isometry_of_norm τ.symm (hσ τ.symm)
    have h1 : dist (τ.symm y) y = dist (Completion.map τ.symm (y : Completion L))
        (y : Completion L) := by
      rw [Completion.map_coe hiso.uniformContinuous, Completion.dist_eq]
    have h2 : dist (Completion.map τ.symm (y : Completion L)) (y : Completion L) ≤
        dist (Completion.map τ.symm (y : Completion L)) (Completion.map τ.symm x) +
          dist x (y : Completion L) := by
      rw [hx τ.symm]
      exact dist_triangle _ _ _
    have h3 : dist (Completion.map τ.symm (y : Completion L)) (Completion.map τ.symm x) =
        dist (y : Completion L) x := hiso.completion_map.dist_eq _ _
    rw [← NNReal.coe_le_coe, hrr]
    simp only [v, NormedField.valuation_apply, coe_nnNorm]
    rw [hzτ, ← dist_eq_norm, h1]
    rw [dist_comm (y : Completion L) x] at h3
    linarith
  have hr0 : 0 < r := by rw [← NNReal.coe_pos, hrr]; linarith
  obtain ⟨a, ha⟩ := Valuation.exists_sub_lt_rpow_neg_mul v p hv hvp y hr0 hconj
  refine ⟨_, ⟨a, rfl⟩, ?_⟩
  have ha' : ‖y - algebraMap E L a‖ < M * (2 * δ) := by
    have := (NNReal.coe_lt_coe.mpr ha)
    rw [NNReal.coe_mul, hrr, ← hM] at this
    simpa only [v, NormedField.valuation_apply, coe_nnNorm] using this
  calc dist x ((algebraMap E L a : L) : Completion L)
      ≤ dist x (y : Completion L) + dist (y : Completion L) ((algebraMap E L a : L) :
          Completion L) := dist_triangle _ _ _
    _ = dist x (y : Completion L) + ‖y - algebraMap E L a‖ := by
        rw [Completion.dist_eq, dist_eq_norm y]
    _ < δ + M * (2 * δ) := add_lt_add hy ha'
    _ = ε := by
        rw [hδ]
        field_simp

/-- **The Ax–Sen–Tate theorem for a complete subfield.** Under the hypotheses of
`AxSenTate.forall_map_eq_iff_mem_closure`, if moreover the image of `E` in `L` is complete, then
an element `x` of the completion `C` of `L` is fixed by the extension of every `σ ∈ Gal(L / E)`
if and only if `x` is the image of an element of `E`. For `ℂ_[p]` and a finite extension `K` of
`ℚ_[p]` in `PadicAlgCl p`, the result without the norm and completeness hypotheses is
`PadicComplex.forall_completionGalois_eq_self_iff_mem_range`. -/
theorem forall_map_eq_iff_mem_range_of_isComplete
    (hσ : ∀ (σ : L ≃ₐ[E] L) (x : L), ‖σ x‖ = ‖x‖) (p : ℕ) [Fact p.Prime] (hp1 : ‖(p : L)‖ < 1)
    (hE : IsComplete (Set.range (algebraMap E L))) (x : Completion L) :
    (∀ σ : L ≃ₐ[E] L, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : E => ((algebraMap E L a : L) : Completion L) := by
  rw [forall_map_eq_iff_mem_closure hσ p hp1 x]
  have hcl : IsClosed (Set.range fun a : E => ((algebraMap E L a : L) : Completion L)) := by
    have hc : IsComplete ((fun y : L => (y : Completion L)) '' Set.range (algebraMap E L)) :=
      (Completion.isUniformInducing_coe L).isComplete_iff.mpr hE
    rw [← Set.range_comp] at hc
    exact hc.isClosed
  rw [hcl.closure_eq]

/-- **The Ax–Sen–Tate theorem, `C ^ G_K = K`** (Fontaine–Ouyang, Proposition 4.9, "in particular";
Brinon–Conrad, Proposition 2.1.2). Let `K` be a complete normed field and `L` an algebraically
closed field of characteristic `0` with a nonarchimedean norm, algebraic over `K`, a normed
`K`-algebra, such that every `σ ∈ Gal(L / K)` preserves the norm, and let `p` be a prime with
`‖p‖ < 1` in `L`. An element `x` of the completion `C` of `L` is fixed by the extension of every
`σ ∈ Gal(L / K)` if and only if `x` is the image of an element of `K`. For `K = ℚ_[p]` and
`L = PadicAlgCl p` the norm hypothesis holds by `spectralNorm_eq_of_equiv`; for `ℂ_[p]` the
hypothesis-free statement is `PadicComplex.forall_completionGalois_eq_self_iff_mem_range`. For a
nontrivially normed `K` with an ultrametric norm the norm hypothesis is discharged in
`AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`. -/
theorem forall_map_eq_iff_mem_range {K : Type*} [NormedField K] [CompleteSpace K]
    [NormedAlgebra K L] [Algebra.IsAlgebraic K L]
    (hσ : ∀ (σ : L ≃ₐ[K] L) (x : L), ‖σ x‖ = ‖x‖) (p : ℕ) [Fact p.Prime] (hp1 : ‖(p : L)‖ < 1)
    (x : Completion L) :
    (∀ σ : L ≃ₐ[K] L, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : K => ((algebraMap K L a : L) : Completion L) := by
  refine forall_map_eq_iff_mem_range_of_isComplete hσ p hp1 ?_ x
  have : Isometry (algebraMap K L) :=
    AddMonoidHomClass.isometry_of_norm (algebraMap K L) (norm_algebraMap' L)
  exact this.isUniformInducing.isComplete_range

/-- **The Ax–Sen–Tate theorem for a closed subgroup** (Fontaine–Ouyang, Proposition 4.9, (4.4) in
characteristic `0`; Brinon–Conrad, Proposition 2.1.2). Let `L` be an algebraically closed field of
characteristic `0` with a nonarchimedean norm, algebraic over a field `K`, such that every
`σ ∈ Gal(L / K)` preserves the norm, let `p` be a prime with `‖p‖ < 1`, and let `H` be a closed
subgroup of `Gal(L / K)` (for the Krull topology). An element `x` of the completion `C` of `L` is
fixed by the extension `Completion.map σ` of every `σ ∈ H` if and only if `x` lies in the closure
in `C` of the fixed field `L ^ H`. If `K` is complete and nontrivially normed with an ultrametric
norm and `L` is a normed `K`-algebra, the norm hypothesis is discharged in
`AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField_of_isUltrametricDist`. -/
theorem forall_mem_map_eq_iff_mem_closure_fixedField {K : Type*} [Field K] [Algebra K L]
    [Algebra.IsAlgebraic K L] (H : ClosedSubgroup Gal(L/K))
    (hσ : ∀ (σ : L ≃ₐ[K] L) (x : L), ‖σ x‖ = ‖x‖) (p : ℕ) [Fact p.Prime] (hp1 : ‖(p : L)‖ < 1)
    (x : Completion L) :
    (∀ σ ∈ H, Completion.map σ x = x) ↔
      x ∈ closure (Set.range fun a : IntermediateField.fixedField (H : Subgroup Gal(L/K)) =>
        ((a : L) : Completion L)) := by
  set F := IntermediateField.fixedField (H : Subgroup Gal(L/K))
  have : CharZero K := RingHom.charZero (algebraMap K L)
  have : IsAlgClosure K L := ⟨inferInstance, inferInstance⟩
  have : Normal K L := IsAlgClosure.normal K L
  have : IsGalois K L := {}
  have : Algebra.IsAlgebraic F L := Algebra.IsAlgebraic.tower_top (K := K) F
  have hF : F.fixingSubgroup = (H : Subgroup Gal(L/K)) :=
    InfiniteGalois.fixingSubgroup_fixedField H
  have hσF : ∀ (σ : L ≃ₐ[F] L) (y : L), ‖σ y‖ = ‖y‖ := fun σ y => hσ (σ.restrictScalars K) y
  rw [show (Set.range fun a : F => ((a : L) : Completion L)) =
      Set.range fun a : F => ((algebraMap F L a : L) : Completion L) from rfl,
    ← forall_map_eq_iff_mem_closure hσF p hp1 x]
  constructor
  · intro hx σ
    have h1 : σ.restrictScalars K ∈ F.fixingSubgroup :=
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun a ha => σ.commutes ⟨a, ha⟩
    rw [hF] at h1
    exact hx _ h1
  · intro hx σ hσH
    have hmem : σ ∈ F.fixingSubgroup := by rw [hF]; exact hσH
    exact hx (IntermediateField.fixingSubgroupEquiv F ⟨σ, hmem⟩)

end Main

section SpectralNorm

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {L : Type*} [NormedField L] [NormedAlgebra K L] [Algebra.IsAlgebraic K L]

/-- Let `K` be a complete nontrivially normed field with an ultrametric norm and `L` a normed field
that is a normed `K`-algebra, algebraic over `K`. Every `σ ∈ Gal(L / K)` preserves the norm of
`L`: by `NormedAlgebra.norm_eq_spectralNorm` the norm is the spectral norm on `L` over `K`, which
`σ` preserves by `spectralNorm_eq_of_equiv`. -/
theorem norm_map_eq_of_completeSpace (σ : L ≃ₐ[K] L) (x : L) : ‖σ x‖ = ‖x‖ := by
  rw [NormedAlgebra.norm_eq_spectralNorm K, NormedAlgebra.norm_eq_spectralNorm K x,
    spectralNorm_eq_of_equiv σ x]

variable [CharZero K] [IsAlgClosed L]

/-- **The Ax–Sen–Tate theorem, `C ^ G_K = K`, for a complete nonarchimedean field**
(J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, Proposition 4.9, (4.5) in
characteristic `0`, §4.1, p. 91, proof pp. 91–92; O. Brinon and B. Conrad, *CMI summer school
notes on p-adic Hodge theory*, Proposition 2.1.2 for `H = G_K`, p. 12). Let `K` be a complete
nontrivially normed field of characteristic `0` with an ultrametric norm, let `p` be a prime with
`‖p‖ < 1` in `K`, and let `L` be an algebraically closed normed field that is a normed
`K`-algebra, algebraic over `K` (so `L` is an algebraic closure of `K` and its norm is the spectral
norm). An element `x` of the completion `C` of `L` is fixed by the extension `Completion.map σ` of
every `σ ∈ Gal(L / K)` if and only if `x` is the image of an element of `K`. This is
`AxSenTate.forall_map_eq_iff_mem_range` with its norm hypothesis discharged by
`AxSenTate.norm_map_eq_of_completeSpace`.

Comparison with the sources: `L` is the algebraic closure `K̄` of `K` (equal to its separable
closure, as `K` has characteristic `0`), `UniformSpace.Completion L` is the field `C` of the
sources, the completion of `K̄`, and `Completion.map σ` is the extension of `σ ∈ G_K` to `C` by
continuity (Fontaine–Ouyang, the paragraph before Question 4.8, p. 91; Brinon–Conrad, the
paragraph before Proposition 2.1.2, p. 12). Fontaine–Ouyang state the result for any complete
nonarchimedean field `K`, Brinon–Conrad for a `p`-adic field `K` (their Definition 1.3.1:
characteristic `0`, complete for a discrete valuation, with perfect residue field of
characteristic `p`), which satisfies the hypotheses here. The valuation need not be discrete nor
the residue field perfect. Not covered: Fontaine–Ouyang's case of characteristic `p` (where
`C ^ G_K` is the completion of the perfect closure of `K`), and in characteristic `0` a field `K`
of residue characteristic `0`, where no prime has `‖p‖ < 1`. -/
theorem forall_map_eq_iff_mem_range_of_isUltrametricDist (p : ℕ) [Fact p.Prime]
    (hp1 : ‖(p : K)‖ < 1) (x : Completion L) :
    (∀ σ : L ≃ₐ[K] L, Completion.map σ x = x) ↔
      x ∈ Set.range fun a : K => ((algebraMap K L a : L) : Completion L) := by
  have : IsUltrametricDist L := (IsUltrametricDist.normedAlgebra_iff K L).mpr inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine forall_map_eq_iff_mem_range norm_map_eq_of_completeSpace p ?_ x
  rwa [← map_natCast (algebraMap K L), norm_algebraMap']

/-- **The Ax–Sen–Tate theorem for a closed subgroup, for a complete nonarchimedean field**
(J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, Proposition 4.9, (4.4) in
characteristic `0`, §4.1, p. 91, proof pp. 91–92; O. Brinon and B. Conrad, *CMI summer school
notes on p-adic Hodge theory*, Proposition 2.1.2, p. 12). Let `K` be a complete nontrivially
normed field of characteristic `0` with an ultrametric norm, let `p` be a prime with `‖p‖ < 1` in
`K`, let `L` be an algebraically closed normed field that is a normed `K`-algebra, algebraic over
`K`, and let `H` be a closed subgroup of `Gal(L / K)` (for the Krull topology). An element `x` of
the completion `C` of `L` is fixed by the extension `Completion.map σ` of every `σ ∈ H` if and
only if `x` lies in the closure in `C` of the fixed field `L ^ H`. This is
`AxSenTate.forall_mem_map_eq_iff_mem_closure_fixedField` with its norm hypothesis discharged by
`AxSenTate.norm_map_eq_of_completeSpace`.

Comparison with the sources: `L`, `UniformSpace.Completion L` and `Completion.map σ` are the
algebraic closure `K̄`, the field `C` and the action of `G_K` on `C` by continuity, as in
`AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`; `H` is a closed subgroup of `G_K`
and `L ^ H` is the field written `L = (K^s)^H` by Fontaine–Ouyang and `L = K̄^H` by
Brinon–Conrad. Since `C` is complete, the closure of `L ^ H` in `C` is its completion, written `L̂`
in the sources, so the statement is their `C ^ H = L̂`. The hypotheses on `K` compare with the
sources as for `AxSenTate.forall_map_eq_iff_mem_range_of_isUltrametricDist`. Not covered:
Fontaine–Ouyang's case of characteristic `p` (completion of the perfect closure of `L ^ H`), a
field `K` of residue characteristic `0`, and Brinon–Conrad's clause for an open subgroup `H` (then
`C ^ H` is the finite extension `L ^ H` of `K`), which is not stated separately. -/
theorem forall_mem_map_eq_iff_mem_closure_fixedField_of_isUltrametricDist
    (H : ClosedSubgroup Gal(L/K)) (p : ℕ) [Fact p.Prime] (hp1 : ‖(p : K)‖ < 1)
    (x : Completion L) :
    (∀ σ ∈ H, Completion.map σ x = x) ↔
      x ∈ closure (Set.range fun a : IntermediateField.fixedField (H : Subgroup Gal(L/K)) =>
        ((a : L) : Completion L)) := by
  have : IsUltrametricDist L := (IsUltrametricDist.normedAlgebra_iff K L).mpr inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine forall_mem_map_eq_iff_mem_closure_fixedField H norm_map_eq_of_completeSpace p ?_ x
  rwa [← map_natCast (algebraMap K L), norm_algebraMap']

end SpectralNorm

end AxSenTate
