/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.HorseshoeData
public import Mathlib.Algebra.Homology.Embedding.Splitting
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# The actual integer horseshoe sequence and its single-complex augmentation

Extend the given natural-number horseshoe diagram by the native embedding of
$\mathbb N$ in $\mathbb Z$. Its three objects are the original injective
resolutions' integer cochain complexes, with the original extended maps.
Native extension of the supplied degreewise splittings proves short exactness.

The actual coaugmentations form a map from the original degree-zero single
sequence. Each component is its existing native quasi-isomorphism. No new
injective resolution, expected sequence Iso or connecting comparison is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.Functor.RightDerived

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S : ShortComplex C} {hS : S.ShortExact}

/-- **The original left horseshoe lift is an actual native resolution morphism.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
short exact $S$ and actual horseshoe data $H$, with $H_i=H.\mathrm{res}_i$.
The given cochain map $H.\phi_f:H_1\to H_2$, together with its original
coaugmentation equation, is the native resolution morphism over $S.f$.
Its underlying cochain map is exactly $H.\phi_f$.
With the native coaugmentations $\iota_i$, it satisfies
$\iota_1^0;H.\phi_f^0=S.f;\iota_2^0$.

Source: derived here. -/
def HorseshoeData.firstResolutionHom (H : HorseshoeData S hS) :
    InjectiveResolution.Hom H.res₁ H.res₂ S.f where
  hom := H.φf
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using H.lift_f

/-- **The original right horseshoe lift is an actual native resolution morphism.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
short exact $S$ and actual horseshoe data $H$, with $H_i=H.\mathrm{res}_i$.
The given cochain map $H.\phi_g:H_2\to H_3$, together with its original
coaugmentation equation, is the native resolution morphism over $S.g$.
Its underlying cochain map is exactly $H.\phi_g$.
With the native coaugmentations $\iota_i$, it satisfies
$\iota_2^0;H.\phi_g^0=S.g;\iota_3^0$.

Source: derived here. -/
def HorseshoeData.secondResolutionHom (H : HorseshoeData S hS) :
    InjectiveResolution.Hom H.res₂ H.res₃ S.g where
  hom := H.φg
  ι_f_zero_comp_hom_f_zero := by
    simpa only [CochainComplex.single₀_map_f_zero] using H.lift_g

/-- **The original horseshoe diagram extends by zero to integer degrees.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$.
Let $S$ be short exact and $H$ actual supplied horseshoe data over $S$,
with $H_i=H.\mathrm{res}_i$ its given injective resolutions.
For the native embedding $e:\mathbb N\hookrightarrow\mathbb Z$, define
$E=H.\mathrm{diagram}\mapsto e.\mathrm{extendFunctor}(C)$.
Its objects are $H_i.\mathrm{cochainComplex}$ and its maps are the native
extensions of $H.\phi_f$ and $H.\phi_g$.

Source: derived here. -/
def HorseshoeData.integerDiagram (H : HorseshoeData S hS) :
    ShortComplex (CochainComplex C ℤ) :=
  H.diagram.map (ComplexShape.embeddingUpNat.extendFunctor C)

/-- **The supplied original row splittings extend to every integer degree.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
short exact $S$ and actual horseshoe data $H$ with its given row splittings.
Let $E=H.\mathrm{integerDiagram}$, $e:\mathbb N\hookrightarrow\mathbb Z$ be native,
and $j:\mathbb Z$. Then $\sigma_j=e.\mathrm{splittingExtend}(H.\mathrm{split},j)$
is an actual splitting of $E_1^j\to E_2^j\to E_3^j$.
Outside the embedding's image the native construction uses zero objects.

Source: derived here. -/
def HorseshoeData.integerSplitting (H : HorseshoeData S hS) (j : ℤ) :
    (H.integerDiagram.map (HomologicalComplex.eval C (.up ℤ) j)).Splitting :=
  ComplexShape.Embedding.splittingExtend ComplexShape.embeddingUpNat H.split j

/-- **The actual integer horseshoe sequence is short exact.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
For $E=H.\mathrm{integerDiagram}$, the native extended splittings in all
$j\in\mathbb Z$ give $\mathrm{ShortExact}(E)$.
There is no incoming exactness or sequence-Iso assumption for $E$.

Source: derived here. -/
lemma HorseshoeData.integerDiagram_shortExact (H : HorseshoeData S hS) :
    H.integerDiagram.ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact H.integerDiagram
    (fun j => (H.integerSplitting j).shortExact)

/-- **The original single sequence has its actual horseshoe augmentation.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
Write $E=H.\mathrm{integerDiagram}$ and $S[0]$ for the native degree-zero
single sequence. The actual coaugmentations $a_i=H_i.\iota'$ form
$a:S[0]\to E$, with $a_1;E.f=S.f[0];a_2$ and
$a_2;E.g=S.g[0];a_3$.

Source: derived here. -/
def HorseshoeData.integerAugmentation (H : HorseshoeData S hS) :
    S.map (HomologicalComplex.single C (.up ℤ) 0) ⟶ H.integerDiagram where
  τ₁ := H.res₁.ι'
  τ₂ := H.res₂.ι'
  τ₃ := H.res₃.ι'
  comm₁₂ := by
    change H.res₁.ι' ≫ H.firstResolutionHom.hom' =
      (CochainComplex.singleFunctor C 0).map S.f ≫ H.res₂.ι'
    exact H.firstResolutionHom.ι'_comp_hom'
  comm₂₃ := by
    change H.res₂.ι' ≫ H.secondResolutionHom.hom' =
      (CochainComplex.singleFunctor C 0).map S.g ≫ H.res₃.ι'
    exact H.secondResolutionHom.ι'_comp_hom'

/-- **The integer horseshoe objects and maps retain their native resolution data.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
For $E=H.\mathrm{integerDiagram}$, one has
$E_i=H_i.\mathrm{cochainComplex}$ for $i=1,2,3$,
$E.f=\mathrm{extendMap}(H.\phi_f,e)$ and
$E.g=\mathrm{extendMap}(H.\phi_g,e)$, with native $e:\mathbb N\hookrightarrow\mathbb Z$.

Source: derived here. -/
lemma HorseshoeData.integerDiagram_data (H : HorseshoeData S hS) :
    H.integerDiagram.X₁ = H.res₁.cochainComplex ∧
      H.integerDiagram.X₂ = H.res₂.cochainComplex ∧
      H.integerDiagram.X₃ = H.res₃.cochainComplex ∧
      H.integerDiagram.f = HomologicalComplex.extendMap H.φf ComplexShape.embeddingUpNat ∧
      H.integerDiagram.g = HomologicalComplex.extendMap H.φg ComplexShape.embeddingUpNat :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **All augmentation components are the original native quasi-isomorphisms.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
For $a=H.\mathrm{integerAugmentation}$, each
$a_i=H_i.\iota':S_i[0]\to H_i.\mathrm{cochainComplex}$ is quasi-isomorphic,
for $i=1,2,3$. These are the actual coaugmentations of the given resolutions.

Source: derived here. -/
lemma HorseshoeData.integerAugmentation_quasiIso (H : HorseshoeData S hS) :
    HomologicalComplex.QuasiIso H.integerAugmentation.τ₁ ∧
      HomologicalComplex.QuasiIso H.integerAugmentation.τ₂ ∧
      HomologicalComplex.QuasiIso H.integerAugmentation.τ₃ := by
  change HomologicalComplex.QuasiIso H.res₁.ι' ∧
    HomologicalComplex.QuasiIso H.res₂.ι' ∧ HomologicalComplex.QuasiIso H.res₃.ι'
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Every negative integer term of the actual horseshoe sequence is zero.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
For $E=H.\mathrm{integerDiagram}$ and $j:\mathbb Z$ with $j<0$,
all three objects $E_1^j,E_2^j,E_3^j$ are zero.
This follows from native extension by zero, rather than a support premise.

Source: derived here. -/
lemma HorseshoeData.integerDiagram_negative (H : HorseshoeData S hS)
    (j : ℤ) (hj : j < 0) :
    IsZero (H.integerDiagram.X₁.X j) ∧ IsZero (H.integerDiagram.X₂.X j) ∧
      IsZero (H.integerDiagram.X₃.X j) := by
  have h : ∀ i : ℕ, ComplexShape.embeddingUpNat.f i ≠ j := by
    intro i
    change (i : ℤ) ≠ j
    omega
  exact ⟨HomologicalComplex.isZero_extend_X H.res₁.cocomplex _ j h,
    HomologicalComplex.isZero_extend_X H.res₂.cocomplex _ j h,
    HomologicalComplex.isZero_extend_X H.res₃.cocomplex _ j h⟩

/-- **A nonnegative integer splitting is the original row splitting under the native chart.**
Fix abelian $C$, short exact $S$ and actual horseshoe data $H$.
For $i:\mathbb N$ and native $e:\mathbb N\hookrightarrow\mathbb Z$, put
$\varepsilon_i=e.\mathrm{extendFunctorCompEvalIso}(C,\mathrm{rfl})$.
Then $H.\mathrm{integerSplitting}(i)$ is the native transport of
$H.\mathrm{split}(i)$ through the short-complex chart induced by
$\varepsilon_i^{-1}$. Its retraction and section are those of that transported splitting.

Source: derived here. -/
lemma HorseshoeData.integerSplitting_nat (H : HorseshoeData S hS) (i : ℕ) :
    H.integerSplitting (i : ℤ) =
      ShortComplex.Splitting.ofIso (H.split i)
        (H.diagram.mapNatIso
          (ComplexShape.embeddingUpNat.extendFunctorCompEvalIso C (i := i) rfl).symm) :=
  ComplexShape.Embedding.splittingExtend_apply ComplexShape.embeddingUpNat H.split rfl

end CategoryTheory.Functor.RightDerived
