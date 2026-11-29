/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Projectivity and injectivity through split short complexes

In a preadditive category, the third term of a split short complex is a retract of its middle
term, so projectivity descends to it. Dually, injectivity descends to the first term. In a
balanced category, a short exact sequence with a split first or second arrow supplies the
corresponding splitting without an additional choice by the caller.
-/

@[expose] public section

namespace CategoryTheory.ShortComplex

variable {C : Type*} [Category* C] [Preadditive C]

namespace Splitting

/-- The third term of a split short complex is projective when its middle term is projective. -/
theorem projective_X₃ {S : ShortComplex C} (s : S.Splitting) [Projective S.X₂] :
    Projective S.X₃ :=
  Retract.projective ⟨s.s, S.g, s.s_g⟩

/-- The first term of a split short complex is injective when its middle term is injective. -/
theorem injective_X₁ {S : ShortComplex C} (s : S.Splitting) [Injective S.X₂] :
    Injective S.X₁ :=
  Retract.injective ⟨S.f, s.r, s.f_r⟩

end Splitting

namespace ShortExact

variable [Balanced C]

/-- Let S = (X₁ →[f] X₂ →[g] X₃) be a short exact sequence in a balanced preadditive
category C. If f is a split monomorphism, its chosen retraction r : X₂ → X₁ determines
a splitting of S, with f ≫ r = 𝟙 X₁. -/
noncomputable def splittingOfIsSplitMono {S : ShortComplex C} (hS : S.ShortExact)
    [IsSplitMono S.f] : S.Splitting :=
  Splitting.ofExactOfRetraction S hS.exact (retraction S.f) (IsSplitMono.id S.f) hS.epi_g

/-- Let S = (X₁ →[f] X₂ →[g] X₃) be a short exact sequence in a balanced preadditive
category C. If g is a split epimorphism, its chosen section s : X₃ → X₂ determines
a splitting of S, with s ≫ g = 𝟙 X₃. -/
noncomputable def splittingOfIsSplitEpi {S : ShortComplex C} (hS : S.ShortExact)
    [IsSplitEpi S.g] : S.Splitting :=
  Splitting.ofExactOfSection S hS.exact (section_ S.g) (IsSplitEpi.id S.g) hS.mono_f

/-- Let S = (X₁ →[f] X₂ →[g] X₃) be a short exact sequence in a balanced preadditive
category C. If f is a split monomorphism and X₂ is projective, then X₃ is projective:
the induced splitting supplies a section s : X₃ → X₂ with s ≫ g = 𝟙 X₃,
exhibiting X₃ as a retract of X₂. -/
theorem projective_X₃ {S : ShortComplex C} (hS : S.ShortExact) [IsSplitMono S.f]
    [Projective S.X₂] : Projective S.X₃ :=
  Splitting.projective_X₃ (splittingOfIsSplitMono hS)

/-- Let S = (X₁ →[f] X₂ →[g] X₃) be a short exact sequence in a balanced preadditive
category C. If g is a split epimorphism and X₂ is injective, then X₁ is injective:
the induced splitting supplies a retraction r : X₂ → X₁ with f ≫ r = 𝟙 X₁,
exhibiting X₁ as a retract of X₂. -/
theorem injective_X₁ {S : ShortComplex C} (hS : S.ShortExact) [IsSplitEpi S.g]
    [Injective S.X₂] : Injective S.X₁ :=
  Splitting.injective_X₁ (splittingOfIsSplitEpi hS)

end ShortExact

end CategoryTheory.ShortComplex
