/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Actual universal morphisms for strict smart truncation support

A morphism from an actual strictly upper-supported cochain complex factors
uniquely through the native smart upper inclusion. Dually, a morphism to a
strictly lower-supported complex descends uniquely along the native smart lower
projection. The morphisms are built from native truncation maps and the earned
isomorphism of the truncation of the strictly supported object; no factorization
or comparison isomorphism is supplied as an outcome premise.

Source: native `truncLEMap`, `truncGEMap`, their native inclusion/projection
naturality, and the native isomorphism criteria for strict support.
-/

@[expose] public section

universe v u

namespace CochainComplex

open CategoryTheory CategoryTheory.Limits HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **Actual upper lift from a strictly supported original source.**
For abelian `C : Type u`, `Category.{v} C`, actual integer cochains `L,K`,
`f : L ⟶ K`, and `L.IsStrictlyLE n`, the native upper lift is
\[
  L\xrightarrow{\iota_{L,n}^{-1}}\tau_{\le n}L
    \xrightarrow{\tau_{\le n}f}\tau_{\le n}K.
\]
The inverse inclusion is earned by actual strict term support of `L`.

Source: native upper truncation map and its strict-support isomorphism instance. -/
noncomputable def liftToSmartUpper {L K : CochainComplex C ℤ} (f : L ⟶ K) (n : ℤ)
    [L.IsStrictlyLE n] : L ⟶ K.truncLE n :=
  inv (L.ιTruncLE n) ≫ truncLEMap f n

/-- **Characteristic equation of the actual upper lift.**
For the same actual `L,K,f,n` and strict upper support of `L`,
\[
  \operatorname{lift}(f)\,\iota_{K,n}=f.
\]
The inclusion on the target is the original native smart truncation morphism.

Source: native `ιTruncLE_naturality` and the earned inverse inclusion identity. -/
lemma liftToSmartUpper_comp_ι {L K : CochainComplex C ℤ} (f : L ⟶ K) (n : ℤ)
    [L.IsStrictlyLE n] : liftToSmartUpper f n ≫ K.ιTruncLE n = f := by
  unfold liftToSmartUpper
  rw [Category.assoc, ιTruncLE_naturality, ← Category.assoc,
    IsIso.inv_hom_id, Category.id_comp]

/-- **Uniqueness of the actual upper lift.**
For the same abelian category, actual `L,K,f,n`, strict upper support of `L`,
and actual `g : L ⟶ τ≤n K`,
\[
  g\,\iota_{K,n}=f\quad\Longrightarrow\quad g=\operatorname{lift}(f).
\]
This is uniqueness of an ordinary complex morphism, not a supplied lifting field.

Source: native monicity of the target smart inclusion and the characteristic equation. -/
lemma liftToSmartUpper_unique {L K : CochainComplex C ℤ} (f : L ⟶ K) (n : ℤ)
    [L.IsStrictlyLE n] (g : L ⟶ K.truncLE n) (hg : g ≫ K.ιTruncLE n = f) :
    g = liftToSmartUpper f n := by
  apply (cancel_mono (K.ιTruncLE n)).1
  exact hg.trans (liftToSmartUpper_comp_ι f n).symm

/-- **Actual lower descent to a strictly supported target.**
For abelian `C : Type u`, `Category.{v} C`, actual integer cochains `K,L`,
`f : K ⟶ L`, and `L.IsStrictlyGE n`, the descent is
\[
  \tau_{\ge n}K\xrightarrow{\tau_{\ge n}f}\tau_{\ge n}L
    \xrightarrow{\pi_{L,n}^{-1}}L.
\]
The inverse projection is earned from the actual strict term support of `L`.

Source: native lower truncation map and its native strict-support isomorphism. -/
noncomputable def descendFromSmartLower {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    [L.IsStrictlyGE n] : K.truncGE n ⟶ L :=
  truncGEMap f n ≫ inv (L.πTruncGE n)

/-- **Characteristic equation of the actual lower descent.**
For the same actual `K,L,f,n` and strict lower support of `L`,
\[
  \pi_{K,n}\,\operatorname{desc}(f)=f.
\]
The source projection is the original native smart truncation map.

Source: native `πTruncGE_naturality` and its earned inverse projection identity. -/
lemma π_comp_descendFromSmartLower {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    [L.IsStrictlyGE n] : K.πTruncGE n ≫ descendFromSmartLower f n = f := by
  unfold descendFromSmartLower
  rw [← Category.assoc, πTruncGE_naturality, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

/-- **Uniqueness of the actual lower descent.**
For the same abelian category, actual `K,L,f,n`, strict lower support of `L`,
and actual `g : τ≥n K ⟶ L`,
\[
  \pi_{K,n}\,g=f\quad\Longrightarrow\quad g=\operatorname{desc}(f).
\]

Source: native epicity of the source projection and the characteristic descent equation. -/
lemma descendFromSmartLower_unique {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ)
    [L.IsStrictlyGE n] (g : K.truncGE n ⟶ L) (hg : K.πTruncGE n ≫ g = f) :
    g = descendFromSmartLower f n := by
  apply (cancel_epi (K.πTruncGE n)).1
  exact hg.trans (π_comp_descendFromSmartLower f n).symm

/-- **Actual upper universal morphism equivalence.**
For the same abelian category, actual integer cochains `L,K`, strict upper
support `L.IsStrictlyLE n`, the native inclusion induces
\[
  (L\to\tau_{\le n}K)\simeq(L\to K).
\]
The inverse function is the actual upper lift, proved unique above.

Source: the characteristic inclusion equation and native monicity. -/
noncomputable def smartUpperHomEquiv (L K : CochainComplex C ℤ) (n : ℤ)
    [L.IsStrictlyLE n] : (L ⟶ K.truncLE n) ≃ (L ⟶ K) where
  toFun g := g ≫ K.ιTruncLE n
  invFun f := liftToSmartUpper f n
  left_inv g := (liftToSmartUpper_unique (g ≫ K.ιTruncLE n) n g rfl).symm
  right_inv f := liftToSmartUpper_comp_ι f n

/-- **Actual lower universal morphism equivalence.**
For the same abelian category, actual integer cochains `K,L`, and strict lower
support `L.IsStrictlyGE n`, the native projection induces
\[
  (\tau_{\ge n}K\to L)\simeq(K\to L).
\]

Source: the actual lower descent, its characteristic equation, and native epicity. -/
noncomputable def smartLowerHomEquiv (K L : CochainComplex C ℤ) (n : ℤ)
    [L.IsStrictlyGE n] : (K.truncGE n ⟶ L) ≃ (K ⟶ L) where
  toFun g := K.πTruncGE n ≫ g
  invFun f := descendFromSmartLower f n
  left_inv g := (descendFromSmartLower_unique (K.πTruncGE n ≫ g) n g rfl).symm
  right_inv f := π_comp_descendFromSmartLower f n

end CochainComplex
