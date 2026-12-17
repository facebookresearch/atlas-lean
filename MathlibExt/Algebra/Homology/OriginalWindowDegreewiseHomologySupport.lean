/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.OriginalWindowDegreewiseSupport
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Three original cell cutoffs identify the actual window homology

Let $K$ be the given cochain complex with its original product chart. Fix the
original lower cutoff $p$, upper cutoff $N$, and homology degree $n$. If the
actual product factors above $N$ vanish in the three original degrees
$\operatorname{prev}(n),n,\operatorname{next}(n)$, the actual band projection
is invertible on those three components. Mathlib's native short-complex
isomorphism criterion therefore makes its actual degree-$n$ homology map
invertible. The assumptions are original cell support, not a homology-map
isomorphism premise.

A zero-preserving coefficient functor preserves each earned component
isomorphism. The same native short-complex argument identifies homology after
applying that functor, without asking it to preserve homology or be exact.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v uI uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} (K : HomologicalComplex C c)
  (X : I → ℕ → C) [∀ i, HasProduct (X i)] (χ : ∀ i, K.X i ≅ ∏ᶜ X i)
  (b : ∀ i j k, X i k ⟶ X j k)
  (a : ∀ i j k, (l : Fin k) → X i l.val ⟶ X j k)
  (hrow : ∀ i j k, K.d i j ≫ (χ j).hom ≫ Pi.π (X j) k =
    (χ i).hom ≫ (Pi.π (X i) k ≫ b i j k +
      ∑ l : Fin k, Pi.π (X i) l.val ≫ a i j k l))
  (p N : ℕ) (n : I)

local notation "q" => countableProductBandProjection K X χ b a hrow p N

/-- **Three original support conditions identify window homology.** Let $K$ be
the given complex of shape $c$ in the abelian category $C$, with original product
factors $X_{j,i}$, chart and triangular differential. For cutoffs $p,N$, write
$q^{p,N}:T^p\to B^{p,N}$ for its original tail-to-band map and $H_n$ for degree-$n$
homology. Assume, for every $i\ge N$,
$\operatorname{IsZero}(X_{c.\mathrm{prev}(n),i})\ \wedge
 \operatorname{IsZero}(X_{n,i})\ \wedge
 \operatorname{IsZero}(X_{c.\mathrm{next}(n),i})$.
The map $H_n(q^{p,N}):H_n(T^p)\to H_n(B^{p,N})$ is an isomorphism.

Source: derived here. -/
lemma originalBandProjection_homologyMap_isIso_of_support
    (hprev : ∀ i : ℕ, N ≤ i → IsZero (X (c.prev n) i))
    (hcenter : ∀ i : ℕ, N ≤ i → IsZero (X n i))
    (hnext : ∀ i : ℕ, N ≤ i → IsZero (X (c.next n) i)) :
    IsIso (homologyMap q n) := by
  haveI : IsIso (q.f (c.prev n)) :=
    originalCochainBandProjection_isIso_f_of_support X p N (c.prev n) K χ b a hrow hprev
  haveI : IsIso (q.f n) :=
    originalCochainBandProjection_isIso_f_of_support X p N n K χ b a hrow hcenter
  haveI : IsIso (q.f (c.next n)) :=
    originalCochainBandProjection_isIso_f_of_support X p N (c.next n) K χ b a hrow hnext
  haveI : IsIso ((shortComplexFunctor C c n).map q) := ShortComplex.isIso_of_isIso _
  haveI : QuasiIsoAt q n := by
    rw [quasiIsoAt_iff]
    infer_instance
  infer_instance

/-- **Zero-preserving coefficients retain supported window homology.** Let
$K$ be the given complex of shape $c$ in the abelian category $C$, with original
product factors $X_{j,i}$, chart and triangular differential. Let
$q^{p,N}:T^p\to B^{p,N}$ be its original band map and $F:C\to D$ a zero-preserving
functor to the abelian category $D$, applied degreewise to complexes. Assume,
for every $i\ge N$,
$\operatorname{IsZero}(X_{c.\mathrm{prev}(n),i})\ \wedge
 \operatorname{IsZero}(X_{n,i})\ \wedge
 \operatorname{IsZero}(X_{c.\mathrm{next}(n),i})$.
The map $H_n(F(q^{p,N})):H_n(F(T^p))\to H_n(F(B^{p,N}))$ is an isomorphism.
Exactness or preservation of homology by $F$ is not an assumption.

Source: derived here. -/
lemma originalMappedBandProjection_homologyMap_isIso_of_support
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hprev : ∀ i : ℕ, N ≤ i → IsZero (X (c.prev n) i))
    (hcenter : ∀ i : ℕ, N ≤ i → IsZero (X n i))
    (hnext : ∀ i : ℕ, N ≤ i → IsZero (X (c.next n) i)) :
    IsIso (homologyMap ((F.mapHomologicalComplex c).map q) n) := by
  let f := (F.mapHomologicalComplex c).map q
  haveI : IsIso (f.f (c.prev n)) :=
    originalFunctorMappedBandComponent_isIso_of_support X p N (c.prev n) K χ b a hrow F hprev
  haveI : IsIso (f.f n) :=
    originalFunctorMappedBandComponent_isIso_of_support X p N n K χ b a hrow F hcenter
  haveI : IsIso (f.f (c.next n)) :=
    originalFunctorMappedBandComponent_isIso_of_support X p N (c.next n) K χ b a hrow F hnext
  haveI : IsIso ((shortComplexFunctor D c n).map f) := ShortComplex.isIso_of_isIso _
  haveI : QuasiIsoAt f n := by
    rw [quasiIsoAt_iff]
    infer_instance
  change IsIso (homologyMap f n)
  infer_instance

end HomologicalComplex
