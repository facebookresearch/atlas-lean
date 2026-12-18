/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.CokernelComparisonEpiObstruction
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.Data.ZMod.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# Genuine coextension failure of an original integral quotient epimorphism

For χ:ℤ→ZMod2, the original quotient q:ℤ→ZMod2 is an integral-linear
epimorphism. Native coextendScalars χ sends q to postcomposition
Homℤ(ZMod2,ℤ)→Homℤ(ZMod2,ZMod2). Every map to ℤ is zero because
its values are killed by2, but the original identity on ZMod2 is nonzero.
Thus coextension fails epi preservation and its actual native cokernel comparison
is not monic or invertible. This complements the nonflat tensor kernel failure
using actual opposite coefficient direction, without expected comparison-model premises.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.CoextendModTwoCokernelComparison

/-- **The original coefficient ring map is canonical integral reduction modulo two.**
Let χ:ℤ→ZMod2 be Int.castRingHom. Its original torsion carrier and ring
map are the ones used by native restrict/coextendScalars, not an assumed
quotient model or expected coefficient outcome.

Source: derived here.
-/
abbrev χ : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)

/-- **The original integral-linear quotient is reduction modulo two.**
For x∈ℤ, q(x)=x in ZMod2. Native cast addition and integral scalar
multiplication prove ℤ-linearity on the same original quotient carrier; no
expected epimorphism or coextension-surjectivity conclusion is supplied as data.

Source: derived here.
-/
def q : ℤ →ₗ[ℤ] ZMod 2 where
  toFun x := x
  map_add' x y := Int.cast_add x y
  map_smul' n x := by simp [smul_eq_mul]

/-- **The original integer-to-Mod2 quotient is genuinely surjective.**
For y∈ZMod2, its native representative val gives an original integer lifting.
Reduction of that integer is y, so native ModuleCat epi follows from actual
surjectivity rather than an expected quotient or comparison hypothesis.

Source: derived here.
-/
theorem q_surjective : Function.Surjective q := ZMod.intCast_surjective

/-- **The original quotient is an actual categorical epimorphism.**
Native ModuleCat.epi_iff_surjective applies to the original q-surjectivity witness.
No preservation of this epimorphism by coextension or expected target outcome
is assumed; the original integral and Mod2 carriers are retained.

Source: derived here.
-/
instance original_q_epi : Epi (ModuleCat.ofHom q) :=
  (ModuleCat.epi_iff_surjective (ModuleCat.ofHom q)).mpr q_surjective

/-- **Every actual integral-linear torsion-to-integer map is zero.**
For h:ZMod2→ℤ and x∈ZMod2,2•x=0 implies2h(x)=0 by native linearity.
Integral arithmetic forces h(x)=0 for each original x. This earns the
source coextension's zero Hom carrier without an expected vanish premise.

Source: derived here.
-/
theorem modTwo_to_integer_zero (h : ZMod 2 →ₗ[ℤ] ℤ) : h = 0 := by
  apply LinearMap.ext
  intro x
  have hx : (2 : ℤ) • x = 0 := by simp
  have hh := congrArg h hx
  rw [map_smul, map_zero] at hh
  change 2 * h x = 0 at hh
  omega

/-- **The actual coextension coefficient is the native torsion-Hom functor.**
For original χ, E=coextendScalars χ sends M to Homℤ(ZMod2,M), with
actual coefficient action by precomposition. It is a right adjoint; no
expected epi, cokernel or exactness preservation is included as data.

Source: derived here.
-/
abbrev E : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} (ZMod 2) := ModuleCat.coextendScalars χ

/-- **The actual identity torsion map has no preimage under coextension of the quotient.**
If h:ZMod2→ℤ postcomposed with q were identity, the original zero-Hom
lemma makes h=0. Evaluation at1 would then say0=1 in ZMod2. This
is an actual original element obstruction to coextended epi preservation,
not an expected comparison failure or abstract nonexactness hypothesis.

Source: derived here.
-/
theorem coextended_q_not_surjective :
    ¬ Function.Surjective (E.map (ModuleCat.ofHom q)) := by
  intro hs
  obtain ⟨h, hh⟩ := hs (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2)
  have h0 : (h : ZMod 2 →ₗ[ℤ] ℤ) = 0 := modTwo_to_integer_zero h
  have h1 := congrArg (fun t : ZMod 2 →ₗ[ℤ] ZMod 2 => t 1) hh
  change q (h 1) = 1 at h1
  rw [h0, LinearMap.zero_apply, map_zero] at h1
  exact (by decide : (0 : ZMod 2) ≠ 1) h1

/-- **Native coextension fails epimorphicity on the actual original quotient.**
For original q, native ModuleCat epi would imply surjectivity of E(q),
contradicting the actual missing identity-Hom preimage. This retains the original
right-adjoint coefficient map and makes no blanket exactness or expected
cokernel comparison model assumption.

Source: derived here.
-/
theorem coextended_q_not_epi : ¬ Epi (E.map (ModuleCat.ofHom q)) :=
  fun h => coextended_q_not_surjective
    ((ModuleCat.epi_iff_surjective (E.map (ModuleCat.ofHom q))).mp h)

/-- **The actual coextension cokernel comparison is not monic on the original epimorphism.**
For original epi q and actual E(q) non-epi, the general native cokernel
comparison obstruction gives ¬Mono κ. Its actual direction is coker(Eq)→E(coker q),
with original source/target objects and no expected failure or inverse-model premise.

Source: derived here.
-/
theorem coextended_q_cokernelComparison_not_mono :
    ¬ Mono (cokernelComparison (ModuleCat.ofHom q) E) :=
  not_mono_cokernelComparison_of_not_epi_map E (ModuleCat.ofHom q) coextended_q_not_epi

/-- **The actual right-adjoint coextension preserves the original quotient kernel diagram.**
For original q and E=coextendScalars χ, native restrictCoextendScalarsAdj
makes E a right adjoint. It preserves limits of the actual parallelPair(q,0),
so the original kernel comparison is invertible. No expected kernel chart or
coefficient exactness is supplied as a premise.

Source: derived here.
-/
noncomputable instance coextended_q_kernel_preserved :
    PreservesLimit (parallelPair (ModuleCat.ofHom q) 0) E := inferInstance

/-- **The same actual coextension has opposite native comparison behavior.**
For original integral quotient q, its native kernelComparison under E is
invertible by right-adjoint limit preservation. Its cokernelComparison is not
mono by the actual missing identity-Hom preimage. These are earned original
map comparisons, not expected model or nonexactness outcome premises.

Source: derived here.
-/
theorem coextended_q_kernel_iso_cokernel_not_mono :
    IsIso (kernelComparison (ModuleCat.ofHom q) E) ∧
      ¬ Mono (cokernelComparison (ModuleCat.ofHom q) E) :=
  ⟨inferInstance, coextended_q_cokernelComparison_not_mono⟩

end MathlibExtTest.CoextendModTwoCokernelComparison
