/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FunctorFamily.EndCoefficientPeriodicity
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Actual target-whiskering transport of coefficient power support

Target whiskering of a natural coefficient map uses the actual target functor
on each component. A faithful additive target functor preserves and reflects
the actual finite-projective nonzero support. Native coefficient End powers
and their original periodic deviations are retained by the native End monoid
map of the whiskering functor.

The support is the existing full finite-projective coefficient support. No
piecewise family, scalar-linear functor over a noncommutative source ring,
or derived-postcomposition comparison is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorFamily

universe uI uR vM uE vE uD vD

namespace MathlibExt.EndCoefficient

variable {ι : Type uI} {R : Type uR} [Ring R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  (H : E ⥤ D) [H.Additive]

/-- **A faithful actual target functor preserves full coefficient nonzero support.**
For \(\alpha_i:F_i\Rightarrow G_i\), target whiskering by \(H\)
has the same actual finite-projective support as the original maps.

**Context.** \(H\) is additive and faithful; the coefficient functors
are arbitrary and the source ring and carrier universe are independent.
The same finite-projective module witnesses both sides.

Source: derived here. -/
theorem finiteProjectiveSupport_whiskerRight_eq [H.Faithful]
    (F G : ι → ModuleCat.{vM} R ⥤ E) (α : ∀ i, F i ⟶ G i) :
    finiteProjectiveCoefficientNonzeroSupport (fun i => F i ⋙ H) (fun i => G i ⋙ H)
      (fun i => whiskerRight (α i) H) = finiteProjectiveCoefficientNonzeroSupport F G α := by
  apply Set.ext
  intro i
  constructor
  · rintro ⟨M, hfin, hproj, hne⟩
    refine ⟨M, hfin, hproj, ?_⟩
    intro h
    apply hne
    change H.map ((α i).app M) = 0
    rw [h, H.map_zero]
  · rintro ⟨M, hfin, hproj, hne⟩
    refine ⟨M, hfin, hproj, ?_⟩
    intro h
    apply hne
    apply H.map_injective
    change H.map ((α i).app M) = H.map 0
    rw [h, H.map_zero]

/-- **Native target whiskering retains actual coefficient end-ring powers.**
Whiskering \(p_n=(e^n).asHom\) by \(H\) is the \(n\)-th native
power of the actual whiskered coefficient End value.

**Context.** The target-whiskering functor is the native one; its End
monoid map and the same actual coefficient functor retain all endpoints.

Source: derived here. -/
theorem whiskerRight_powerFamily {F : ModuleCat.{vM} R ⥤ E} (e : End F) (n : ℕ) :
    whiskerRight (powerFamily e n) H =
      ((((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H).mapEndRingHom F e) ^ n).asHom := by
  exact MathlibExt.EndHom.mapEnd_pow_asHom
    ((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H) e n

/-- **Actual periodic deviations retain target whiskering.**
Whiskering \(d_n=p_{n+q}-p_n\) equals the same actual difference of
the two native whiskered coefficient powers.

**Context.** Native additive target whiskering preserves the original
coefficient subtraction, not a desired periodicity or zero outcome.

Source: derived here. -/
theorem whiskerRight_deviationFamily {F : ModuleCat.{vM} R ⥤ E}
    (e : End F) (q n : ℕ) :
    whiskerRight (deviationFamily e q n) H =
      powerFamily (((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H).mapEndRingHom F e)
        (n + q) -
        powerFamily (((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H).mapEndRingHom F e)
          n := by
  change ((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H).map
    (powerFamily e (n + q) - powerFamily e n) = _
  rw [Functor.map_sub]
  exact congrArg₂ (· - ·) (whiskerRight_powerFamily H e (n + q))
    (whiskerRight_powerFamily H e n)

/-- **A faithful actual target functor preserves the full native power support.**
The coefficient powers of the native whiskered endomorphism have exactly
the original finite-projective power support.

**Context.** All powers are actual native End values. The comparison
uses component faithfulness and the native power law, without a new support factory.

Source: derived here. -/
theorem finiteProjective_powerSupport_target_eq [H.Faithful]
    {F : ModuleCat.{vM} R ⥤ E} (e : End F) :
    finiteProjectiveCoefficientNonzeroSupport (fun _ : ℕ => F ⋙ H) (fun _ : ℕ => F ⋙ H)
      (powerFamily (((Functor.whiskeringRight (ModuleCat.{vM} R) E D).obj H).mapEndRingHom F e)) =
        finiteProjectiveCoefficientNonzeroSupport (fun _ : ℕ => F) (fun _ : ℕ => F)
          (powerFamily e) := by
  simpa only [whiskerRight_powerFamily] using
    finiteProjectiveSupport_whiskerRight_eq H (fun _ : ℕ => F) (fun _ : ℕ => F) (powerFamily e)

end MathlibExt.EndCoefficient
