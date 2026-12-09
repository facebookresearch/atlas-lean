/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import MathlibExt.Algebra.DescentCofaces

/-!
# Descent data for quasi-coherent sheaves
-/

@[expose] public noncomputable section

universe u v

namespace WantedExt.AlgebraicGeometry.DescentDatumWanted

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

abbrev OverlapData {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) :=
  Σ F : ∀ i, (X i).Modules,
    ∀ i j, (Scheme.Modules.pullback (pullback.fst (f i) (f j))).obj (F i) ≅
      (Scheme.Modules.pullback (pullback.snd (f i) (f j))).obj (F j)

def pullOverlap {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (D : OverlapData f) (i j : I)
    {Y : Scheme.{u}} (a : Y ⟶ X i) (b : Y ⟶ X j)
    (h : a ≫ f i = b ≫ f j) :
    (Scheme.Modules.pullback a).obj (D.1 i) ≅
      (Scheme.Modules.pullback b).obj (D.1 j) :=
  let c := pullback.lift a b h
  ((Scheme.Modules.pullbackCongr (pullback.lift_fst a b h)).symm.app (D.1 i)) ≪≫
    ((Scheme.Modules.pullbackComp c (pullback.fst (f i) (f j))).symm.app (D.1 i)) ≪≫
    (Scheme.Modules.pullback c).mapIso (D.2 i j) ≪≫
    ((Scheme.Modules.pullbackComp c (pullback.snd (f i) (f j))).app (D.1 j)) ≪≫
    ((Scheme.Modules.pullbackCongr (pullback.lift_snd a b h)).app (D.1 j))

def Cocycle {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (D : OverlapData f) : Prop :=
  ∀ i j k,
    let r : pullback (f i) (f j) ⟶ S := pullback.fst (f i) (f j) ≫ f i
    let q₀ : pullback r (f k) ⟶ X i :=
      pullback.fst r (f k) ≫ pullback.fst (f i) (f j)
    let q₁ : pullback r (f k) ⟶ X j :=
      pullback.fst r (f k) ≫ pullback.snd (f i) (f j)
    let q₂ : pullback r (f k) ⟶ X k := pullback.snd r (f k)
    let h₀₁ : q₀ ≫ f i = q₁ ≫ f j := by
      simpa only [q₀, q₁, Category.assoc] using
        congrArg (fun g => pullback.fst r (f k) ≫ g)
          (pullback.condition (f := f i) (g := f j))
    let h₀₂ : q₀ ≫ f i = q₂ ≫ f k := by
      exact (Category.assoc _ _ _).trans (pullback.condition (f := r) (g := f k))
    let h₁₂ : q₁ ≫ f j = q₂ ≫ f k := h₀₁.symm.trans h₀₂
    (pullOverlap f D i j q₀ q₁ h₀₁).hom ≫
        (pullOverlap f D j k q₁ q₂ h₁₂).hom =
      (pullOverlap f D i k q₀ q₂ h₀₂).hom

abbrev Datum {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) :=
  {D : OverlapData f // (∀ i, SheafOfModules.IsQuasicoherent.{u} (D.1 i)) ∧ Cocycle f D}

abbrev Hom {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (D E : Datum f) :=
  {α : ∀ i, D.val.1 i ⟶ E.val.1 i // ∀ i j,
    (Scheme.Modules.pullback (pullback.fst (f i) (f j))).map (α i) ≫
        (E.val.2 i j).hom =
      (D.val.2 i j).hom ≫
        (Scheme.Modules.pullback (pullback.snd (f i) (f j))).map (α j)}

def canonicalOverlap {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (F : S.Modules) (i j : I) :
    (Scheme.Modules.pullback (pullback.fst (f i) (f j))).obj
        ((Scheme.Modules.pullback (f i)).obj F) ≅
      (Scheme.Modules.pullback (pullback.snd (f i) (f j))).obj
        ((Scheme.Modules.pullback (f j)).obj F) :=
  (Scheme.Modules.pullbackComp (pullback.fst (f i) (f j)) (f i)).app F ≪≫
    (Scheme.Modules.pullbackCongr (pullback.condition (f := f i) (g := f j))).app F ≪≫
    (Scheme.Modules.pullbackComp (pullback.snd (f i) (f j)) (f j)).symm.app F

def Effective {I : Type v} {S : Scheme.{u}} {X : I → Scheme.{u}}
    (f : ∀ i, X i ⟶ S) (D : Datum f) : Prop :=
  ∃ F : S.Modules, SheafOfModules.IsQuasicoherent.{u} F ∧
    ∃ α : ∀ i, (Scheme.Modules.pullback (f i)).obj F ≅ D.val.1 i,
      ∀ i j,
        (Scheme.Modules.pullback (pullback.fst (f i) (f j))).map (α i).hom ≫
            (D.val.2 i j).hom =
          (canonicalOverlap f F i j).hom ≫
            (Scheme.Modules.pullback (pullback.snd (f i) (f j))).map (α j).hom

/-- The definition of quasi-coherent descent data, together with its morphisms and
effectivity predicate, for an arbitrary family `f i : X i ⟶ S`. The returned bundle
is required to equal `⟨Datum f, Hom f, Effective f⟩`, fixing all three notions.

In `Datum f`, the module sheaves are quasi-coherent and the overlap isomorphisms
satisfy `p₀₁⁎ φ i j ≫ p₁₂⁎ φ j k = p₀₂⁎ φ i k`. The triple fiber product is
represented as `(X i ×[S] X j) ×[S] X k`; `pullOverlap` includes the canonical
pullback-composition identifications. In `Hom f D E`, the module morphisms satisfy
`p₀⁎ α i ≫ ψ i j = φ i j ≫ p₁⁎ α j`. The predicate `Effective f D` means that
a quasi-coherent module sheaf `F` on `S` admits isomorphisms `f i ⁎ F ≅ D.val.1 i`
compatible with `canonicalOverlap f F i j`. No flatness, covering, finiteness, or
nonemptiness hypothesis is imposed, and effectivity is not asserted for every datum.

Sources: The Stacks Project, Definitions
[023B](https://stacks.math.columbia.edu/tag/023B) and
[023D](https://stacks.math.columbia.edu/tag/023D), and A. Vistoli,
*Grothendieck topologies, fibered categories and descent theory*,
§4.2.1, pp. 83–85 (2005). -/
def_wanted descentDatum {I : Type v} (S : Scheme.{u}) (X : I → Scheme.{u})
    (f : ∀ i, X i ⟶ S) :
    {T : (Σ D : Type (max (u + 1) v), (D → D → Type (max u v)) × (D → Prop)) //
      T = ⟨Datum f, Hom f, Effective f⟩}

end WantedExt.AlgebraicGeometry.DescentDatumWanted
