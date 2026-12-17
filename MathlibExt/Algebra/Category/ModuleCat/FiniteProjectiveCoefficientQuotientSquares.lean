/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.ModuleCat.FiniteProjectiveCoefficientQuotientIso

/-!
# Exact coefficient-operator transport across actual endpoint squares

A commuting square of actual coefficient transformations and given endpoint
isomorphisms induces the corresponding commuting square on quotient class
modules. The earned endpoint equivalences transport the actual operator
kernel and range in both directions. All source and target maps retain their
original categorical order.

The commuting equation is the actual input square, not a requested quotient
isomorphism. No coefficient functor exactness or pointwise replacement lift
is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uR vM uE vE

namespace MathlibExt.FiniteProjectiveCoefficientQuotient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Preadditive E]
  {F F' G G' H H' : ModuleCat.{vM} R ⥤ E}
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive] [H.Additive] [H'.Additive]

/-- **An actual endpoint square induces the original ordered quotient square.**
If \(\beta\gg u=t\gg\beta'\), then
\(T_{s,u}(\operatorname{post}_\beta(q))=
\operatorname{post}_{\beta'}(T_{s,t}(q))\).

**Context.** \(s:F\cong F'\), \(t:G\cong G'\), and \(u:H\cong H'\)
are actual coefficient isomorphisms, while \(\beta:G\Rightarrow H\) and
\(\beta':G'\Rightarrow H'\) are the original natural transformations.

Source: derived here. -/
theorem postcomp_square (s : F ≅ F') (t : G ≅ G') (u : H ≅ H')
    (β : G ⟶ H) (β' : G' ⟶ H') (hs : β ≫ u.hom = t.hom ≫ β') (q : Class F G) :
    transport s u (postcomp β q) = postcomp β' (transport s t q) := by
  obtain ⟨α, rfl⟩ := (vanishingKernel F G).mkQ_surjective q
  simp only [postcomp_classProjection, transport_classProjection, Category.assoc]
  rw [hs]

/-- **Actual endpoint transport detects operator-kernel membership in both directions.**
For the same square, \(\operatorname{post}_{\beta'}(T_{s,t}(q))=0\)
holds exactly when \(\operatorname{post}_\beta(q)=0\).

**Context.** Injectivity of the already earned target transport
equivalence supplies the reverse implication; no expected kernel comparison is assumed.

Source: derived here. -/
theorem postcomp_transport_zero_iff (s : F ≅ F') (t : G ≅ G') (u : H ≅ H')
    (β : G ⟶ H) (β' : G' ⟶ H') (hs : β ≫ u.hom = t.hom ≫ β') (q : Class F G) :
    postcomp β' (transport s t q) = 0 ↔ postcomp β q = 0 := by
  rw [← postcomp_square s t u β β' hs q]
  constructor
  · intro h
    apply (transportEquiv s u).injective
    change transport s u (postcomp β q) = transport s u 0
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

/-- **Actual endpoint transport preserves the quotient operator range.**
The class \(T_{s,u}(q)\) is in \(\operatorname{range}(\operatorname{post}_{\beta'})\)
exactly when \(q\) is in \(\operatorname{range}(\operatorname{post}_\beta)\).

**Context.** The given source and target transport equivalences provide
actual preimages. The same global quotient-class witness is transported;
unrelated pointwise coefficient lifts are not combined.

Source: derived here. -/
theorem transport_mem_range_postcomp_iff (s : F ≅ F') (t : G ≅ G') (u : H ≅ H')
    (β : G ⟶ H) (β' : G' ⟶ H') (hs : β ≫ u.hom = t.hom ≫ β') (q : Class F H) :
    transport s u q ∈ (postcomp (F := F') β').range ↔ q ∈ (postcomp (F := F) β).range := by
  constructor
  · rintro ⟨q', hq'⟩
    refine ⟨transport s.symm t.symm q', ?_⟩
    apply (transportEquiv s u).injective
    change transport s u (postcomp β (transport s.symm t.symm q')) = transport s u q
    rw [postcomp_square s t u β β' hs, transport_transport_symm, hq']
  · rintro ⟨q', hq'⟩
    refine ⟨transport s t q', ?_⟩
    rw [← postcomp_square s t u β β' hs, hq']

/-- **The kernel submodule transports by the actual source class equivalence.**
For the displayed square, the image of \(\ker\operatorname{post}_\beta\)
under \(T_{s,t}\) is \(\ker\operatorname{post}_{\beta'}\).

**Context.** The native submodule image contains actual class witnesses;
surjectivity of the given endpoint equivalence earns the reverse inclusion.

Source: derived here. -/
theorem ker_postcomp_map_transport (s : F ≅ F') (t : G ≅ G') (u : H ≅ H')
    (β : G ⟶ H) (β' : G' ⟶ H') (hs : β ≫ u.hom = t.hom ≫ β') :
    (postcomp (F := F) β).ker.map (transport s t) = (postcomp (F := F') β').ker := by
  apply Submodule.ext
  intro q'
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (postcomp_transport_zero_iff s t u β β' hs q).mpr hq
  · intro hq'
    refine ⟨transport s.symm t.symm q', ?_, transport_transport_symm s t q'⟩
    apply (postcomp_transport_zero_iff s t u β β' hs _).mp
    rw [transport_transport_symm]
    exact hq'

end MathlibExt.FiniteProjectiveCoefficientQuotient
