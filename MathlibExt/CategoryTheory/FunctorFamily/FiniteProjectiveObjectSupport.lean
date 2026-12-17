/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveObjectVanishing
public import MathlibExt.CategoryTheory.FunctorFamily.FiniteProjectiveCoefficientZeroProfiles

/-!
# Actual nonzero-object support on finite projective modules

The support of a functor family records an actual finite projective module
whose image is not zero. The identity transformation identifies it with
the existing nonzero-coefficient support and, under additivity, detects it
on the small regular generator. The same identification carries strict
uniform vanishing bounds and actual nonzero boundary witnesses.

No exact degree is assigned to a family with empty support. The object
test is the native identity-zero characterization, not a supplied zero
isomorphism, preferred resolution or finite-free model outcome.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits

universe uI uR vM uE vE

namespace CategoryTheory.FunctorFamily

variable {I : Type uI} {R : Type uR} [Ring R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]

/-- **Actual nonzero finite-projective object support.** The index \(i\)
belongs when a finitely generated projective \(M\) satisfies
\(\neg\operatorname{IsZero}(F_i(M))\).

**Hypotheses.** \(R\) is a ring and the target is preadditive. The definition
does not require additive functors, a small generator, a bounded family,
or an assumed nonzero object.

Source: derived here. -/
def finiteProjectiveObjectNonzeroSupport (F : I → ModuleCat.{vM} R ⥤ E) : Set I :=
  {i | ∃ M : ModuleCat.{vM} R,
    Module.Finite R M ∧ Module.Projective R M ∧ ¬ IsZero ((F i).obj M)}

/-- **Object support is identity-coefficient support.** The actual object
support equals the nonzero support of \(1_{F_i}\), using
\(\operatorname{IsZero}(F_i(M))\leftrightarrow 1_{F_i(M)}=0\).

**Hypotheses.** Only a ring and preadditive target are needed. No additive
functor hypothesis or global zero-object choice is inserted into this
comparison of the two actual witness predicates.

Source: derived here. -/
theorem finiteProjectiveObjectNonzeroSupport_eq_identitySupport
    (F : I → ModuleCat.{vM} R ⥤ E) :
    finiteProjectiveObjectNonzeroSupport F =
      finiteProjectiveCoefficientNonzeroSupport F F (fun i => 𝟙 (F i)) := by
  apply Set.ext
  intro i
  change (∃ M : ModuleCat.{vM} R,
    Module.Finite R M ∧ Module.Projective R M ∧ ¬ IsZero ((F i).obj M)) ↔
    ∃ M : ModuleCat.{vM} R,
      Module.Finite R M ∧ Module.Projective R M ∧ ¬ (𝟙 ((F i).obj M)) = 0
  simp only [IsZero.iff_id_eq_zero]

section Detection

variable [Small.{vM} R]

/-- **All object-support indices are detected at the generator.** The
support is exactly \(\{i\mid\neg\operatorname{IsZero}(F_i(\operatorname{Shrink}R))\}\).

**Hypotheses.** \(R\) is small in the carrier universe and every \(F_i\)
is additive. The target and index universes are independent; all finite
projective modules remain in the left-hand witness predicate.

Source: derived here. -/
theorem finiteProjectiveObjectNonzeroSupport_eq_generator
    (F : I → ModuleCat.{vM} R ⥤ E) [instF : ∀ i, (F i).Additive] :
    finiteProjectiveObjectNonzeroSupport F =
      {i | ¬ IsZero ((F i).obj (ModuleCat.of R (Shrink.{vM} R)))} := by
  apply Set.ext
  intro i
  letI : (F i).Additive := instF i
  exact Functor.exists_finite_projective_nonzero_obj_iff (F i)

/-- **Uniform object vanishing is generator vanishing.** For the strict
window \(n>d\), vanishing of all finite-projective images is equivalent
to vanishing of the generator images in that window.

**Hypotheses.** \(R\) is small in the carrier universe, every functor is
additive, and \(E\) is preadditive. Neither vanishing side is assumed as an
outcome; the equivalence keeps the stated strict degree bound.

Source: derived here. -/
theorem finiteProjectiveObject_holdsAbove_iff
    (F : ℕ → ModuleCat.{vM} R ⥤ E) [instF : ∀ n, (F n).Additive] (d : ℕ) :
    (∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → IsZero ((F n).obj M)) ↔
      ∀ n : ℕ, d < n → IsZero ((F n).obj (ModuleCat.of R (Shrink.{vM} R))) := by
  constructor
  · intro h n hn
    letI : (F n).Additive := instF n
    exact (Functor.isZero_obj_on_finite_projectives_iff (F n)).mp (h n hn)
  · intro h n hn
    letI : (F n).Additive := instF n
    exact (Functor.isZero_obj_on_finite_projectives_iff (F n)).mpr (h n hn)

/-- **Exact object boundary is a nonzero generator boundary.** A strict
finite-projective vanishing bound \(d\) and an actual nonzero image in
degree \(d\) are equivalent to that bound and nonzero image at the generator.

**Hypotheses.** All functors are additive and \(R\) is small in the carrier
universe. A boundary witness occurs in the conclusion, with no assignment
of degree zero to a failure-free family.

Source: derived here. -/
theorem finiteProjectiveObject_hasDimension_iff
    (F : ℕ → ModuleCat.{vM} R ⥤ E) [instF : ∀ n, (F n).Additive] (d : ℕ) :
    ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → IsZero ((F n).obj M)) ∧
      d ∈ finiteProjectiveObjectNonzeroSupport F) ↔
      ((∀ n : ℕ, d < n → IsZero ((F n).obj (ModuleCat.of R (Shrink.{vM} R)))) ∧
        ¬ IsZero ((F d).obj (ModuleCat.of R (Shrink.{vM} R)))) := by
  simp only [finiteProjectiveObject_holdsAbove_iff F d,
    finiteProjectiveObjectNonzeroSupport_eq_generator F, Set.mem_setOf_eq]

/-- **Empty object support excludes every exact boundary.** If the actual
finite-projective object support is empty, no strict bound \(d\) can be
paired with an actual nonzero boundary object in degree \(d\).

**Hypotheses.** The target is preadditive. The contradiction uses support
membership directly, so no additivity or chosen-generator hypothesis is
needed in the empty-support assertion itself.

Source: derived here. -/
theorem not_finiteProjectiveObject_hasDimension_of_support_eq_empty
    (F : ℕ → ModuleCat.{vM} R ⥤ E)
    (h : finiteProjectiveObjectNonzeroSupport F = ∅) (d : ℕ) :
    ¬ ((∀ n : ℕ, d < n → ∀ M : ModuleCat.{vM} R,
      Module.Finite R M → Module.Projective R M → IsZero ((F n).obj M)) ∧
      d ∈ finiteProjectiveObjectNonzeroSupport F) := by
  intro hd
  have hmem := hd.2
  rw [h] at hmem
  exact hmem

end Detection

end CategoryTheory.FunctorFamily
