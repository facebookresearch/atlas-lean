/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.NativeShortComplexRetractExactness
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Native short exactness descends through actual original short-complex retracts

For original i:S→T,r:T→S with i;r=id_S, native homology descends exactness.
The original first/last component retractions and actual row squares descend
monicity of T.f and epimorphicity of T.g. Thus T.ShortExact implies
S.ShortExact, with no whole-row isomorphism, expected kernel chart or supplied
source exactness outcome. The proof retains all original category worlds and maps.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe uC vC

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {S T : ShortComplex C} [S.HasHomology] [T.HasHomology]
  (i : S ⟶ T) (r : T ⟶ S) (hir : i ≫ r = 𝟙 S)

include hir

/-- **Original first-arrow monicity descends through an actual short-complex retract.**
For i,r,hir and Mono T.f, if a;S.f=b;S.f then the original i row square
 gives (a;i₁);T.f=(b;i₁);T.f. Cancel T.f and the actual split mono i₁,
whose retraction r₁ comes from i;r=id. No expected source monicity or
isomorphic sequence model is assumed.

Source: derived here.
-/
theorem mono_f_of_native_retract [Mono T.f] : Mono S.f := by
  have h₁ := congrArg (fun f => f.τ₁) hir
  letI : IsSplitMono i.τ₁ := IsSplitMono.mk' ⟨r.τ₁, h₁⟩
  constructor
  intro Z a b hab
  apply (cancel_mono i.τ₁).mp
  apply (cancel_mono T.f).mp
  simpa only [Category.assoc, ← i.comm₁₂] using congrArg (fun f => f ≫ i.τ₂) hab

/-- **Original last-arrow epimorphicity descends through an actual short-complex retract.**
For i,r,hir and Epi T.g, equality S.g;a=S.g;b postcomposes the original
r square to T.g;(r₃;a)=T.g;(r₃;b). Cancel T.g and actual split epi r₃,
whose section i₃ is the original component retract equation. No expected
source epimorphicity or coefficient exactness is supplied as data.

Source: derived here.
-/
theorem epi_g_of_native_retract [Epi T.g] : Epi S.g := by
  have h₃ := congrArg (fun f => f.τ₃) hir
  letI : IsSplitEpi r.τ₃ := IsSplitEpi.mk' ⟨i.τ₃, h₃⟩
  constructor
  intro Z a b hab
  apply (cancel_epi r.τ₃).mp
  apply (cancel_epi T.g).mp
  simpa only [← Category.assoc, r.comm₂₃] using congrArg (fun f => r.τ₂ ≫ f) hab

/-- **Native original short exactness descends through an actual row retract.**
For T.ShortExact and original i,r,hir, native homology gives S.Exact,
while the original split component maps and row squares give Mono S.f and
Epi S.g. These are native S.ShortExact fields, requiring no expected
homology isomorphism, source splitting or coefficient-result premise.

Source: derived here.
-/
theorem shortExact_of_native_retract (hT : T.ShortExact) : S.ShortExact := by
  letI := hT.mono_f
  letI := hT.epi_g
  exact ⟨exact_of_native_retract i r hir hT.exact,
    mono_f_of_native_retract i r hir, epi_g_of_native_retract i r hir⟩

end CategoryTheory.ShortComplex
