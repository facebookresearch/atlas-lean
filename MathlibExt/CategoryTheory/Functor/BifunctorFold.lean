/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.Data.List.OfFn
public import MathlibExt.CategoryTheory.CommSq.HomCongr

/-!
# Finite folds of a bifunctor action

A bifunctor `F : C ⥤ D ⥤ C` acts successively on a prefix object of `C`
and a finite ordered list of objects of `D`. The result is functorial
in the prefix. Isomorphisms of the prefix and all factors give an
isomorphism of the folds, natural with respect to a prefix square.

For a monoidal category, use its curried tensor bifunctor.
The object and morphism universes of the two categories are independent.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uC vC uD vD

namespace CategoryTheory.Functor.BifunctorFold

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]

/-- Let `C` and `D` be categories and `F : C ⥤ D ⥤ C` a bifunctor.
For `P ∈ C` and an ordered list of factors in `D`, form their left fold:
the empty list gives `P`, and folding `M :: Ms` continues from `F(P,M)`
along `Ms`. Thus three factors give `F(F(F(P,M₁),M₂),M₃)`. -/
def obj (F : C ⥤ D ⥤ C) : C → List D → C
  | P, [] => P
  | P, M :: Ms => obj F ((F.obj P).obj M) Ms

/-- For a bifunctor `F : C ⥤ D ⥤ C`, a morphism `f : P → Q` and an
ordered list `Ms` in `D`, there is a morphism from the fold with prefix
`P` to the fold with prefix `Q`. It is `f` for the empty list; each
successive factor applies the morphism induced by `F` in its first variable. -/
def map (F : C ⥤ D ⥤ C) {P Q : C} (f : P ⟶ Q) :
    ∀ Ms : List D, obj F P Ms ⟶ obj F Q Ms
  | [] => f
  | M :: Ms => map F ((F.map f).app M) Ms

variable (F : C ⥤ D ⥤ C)

@[simp] theorem obj_nil (P : C) : obj F P [] = P := rfl

@[simp] theorem obj_cons (P : C) (M : D) (Ms : List D) :
    obj F P (M :: Ms) = obj F ((F.obj P).obj M) Ms := rfl

@[simp] theorem map_nil {P Q : C} (f : P ⟶ Q) : map F f [] = f := rfl

@[simp] theorem map_cons {P Q : C} (f : P ⟶ Q) (M : D) (Ms : List D) :
    map F f (M :: Ms) = map F ((F.map f).app M) Ms := rfl

/-- For categories `C`, `D`, a bifunctor `F : C ⥤ D ⥤ C`, an object
`P ∈ C` and a finite ordered list `Ms` in `D`, folding the identity of
`P` gives the identity of the folded object. -/
@[simp] theorem map_id (P : C) (Ms : List D) :
    map F (𝟙 P) Ms = 𝟙 (obj F P Ms) := by
  induction Ms generalizing P with
  | nil => rfl
  | cons M Ms ih =>
      change map F ((F.map (𝟙 P)).app M) Ms = 𝟙 (obj F ((F.obj P).obj M) Ms)
      rw [F.map_id]
      exact ih ((F.obj P).obj M)

/-- For a bifunctor `F : C ⥤ D ⥤ C`, composable morphisms `f : P → Q`
and `g : Q → U`, and a fixed ordered list `Ms` in `D`, folding `f ≫ g`
gives the composite of the two folded prefix morphisms, in the same order. -/
theorem map_comp {P Q U : C} (f : P ⟶ Q) (g : Q ⟶ U) (Ms : List D) :
    map F (f ≫ g) Ms = map F f Ms ≫ map F g Ms := by
  induction Ms generalizing P Q U with
  | nil => rfl
  | cons M Ms ih =>
      change map F ((F.map (f ≫ g)).app M) Ms =
        map F ((F.map f).app M) Ms ≫ map F ((F.map g).app M) Ms
      have h : (F.map (f ≫ g)).app M = (F.map f).app M ≫ (F.map g).app M :=
        congrArg (fun a : F.obj P ⟶ F.obj U => a.app M) (F.map_comp f g)
      rw [h]
      exact ih _ _

/-- Given categories `C`, `D`, a bifunctor `F : C ⥤ D ⥤ C` and a fixed
finite ordered list `Ms` of objects of `D`, folding along `Ms` defines
an endofunctor of `C`. Its object map is the left fold, and its morphism
map applies each factor to the given prefix morphism. -/
def functor (F : C ⥤ D ⥤ C) (Ms : List D) : C ⥤ C where
  obj P := obj F P Ms
  map f := map F f Ms
  map_id P := map_id F P Ms
  map_comp f g := map_comp F f g Ms

/-- For a bifunctor `F : C ⥤ D ⥤ C`, a prefix `P ∈ C` and lists `Ms`,
`Ns` in `D`, folding their concatenation is the same object as first
folding `Ms` from `P` and then folding `Ns` from that result. Both orders
within the lists and the order of the two lists are preserved. -/
theorem obj_append (P : C) (Ms Ns : List D) :
    obj F P (Ms ++ Ns) = obj F (obj F P Ms) Ns := by
  induction Ms generalizing P with
  | nil => rfl
  | cons M Ms ih => exact ih ((F.obj P).obj M)

/-- For a bifunctor `F : C ⥤ D ⥤ C`, a morphism `f : P → Q` and lists
`Ms`, `Ns` in `D`, the morphism obtained by folding along `Ms ++ Ns`
agrees with first folding `f` along `Ms` and then folding that morphism
along `Ns`, after the source and target objects are identified by the
append formula for the fold. -/
theorem map_append {P Q : C} (f : P ⟶ Q) (Ms Ns : List D) :
    map F f (Ms ++ Ns) ≫ eqToHom (obj_append F Q Ms Ns) =
      eqToHom (obj_append F P Ms Ns) ≫ map F (map F f Ms) Ns := by
  induction Ms generalizing P Q with
  | nil =>
    change map F f Ns ≫ 𝟙 _ = 𝟙 _ ≫ map F f Ns
    simp only [Category.comp_id, Category.id_comp]
  | cons M Ms ih => exact ih ((F.map f).app M)

/-- Changing the factor list by equality commutes with every folded prefix map. -/
@[reassoc]
theorem map_eqToHom {P Q : C} (f : P ⟶ Q) {Ms Ns : List D} (h : Ms = Ns) :
    map F f Ms ≫ eqToHom (congrArg (obj F Q) h) =
      eqToHom (congrArg (obj F P) h) ≫ map F f Ns := by
  cases h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Let `F : C ⥤ D ⥤ C` be a bifunctor, `e : P ≅ Q` an isomorphism,
and `M`, `N` ordered families in `D` indexed by `Fin n`. Isomorphisms
`h(j) : M(j) ≅ N(j)` induce an isomorphism between the folds with
prefixes `P`, `Q` and factors `M`, `N`, respectively. The factors retain
their index order, and for `n = 0` the isomorphism is `e`. -/
def iso (F : C ⥤ D ⥤ C) :
    ∀ {n : ℕ} {P Q : C} (_e : P ≅ Q) (M N : Fin n → D) (_h : ∀ j, M j ≅ N j),
      obj F P (List.ofFn M) ≅ obj F Q (List.ofFn N)
  | 0, P, Q, e, M, N, h =>
      eqToIso (congrArg (obj F P) (List.ofFn_zero (f := M))) ≪≫ e ≪≫
        (eqToIso (congrArg (obj F Q) (List.ofFn_zero (f := N)))).symm
  | n + 1, P, Q, e, M, N, h =>
      eqToIso (congrArg (obj F P) (List.ofFn_succ (f := M))) ≪≫
        iso F ((Functor.uncurry.obj F).mapIso (Iso.prod e (h 0)))
          (Fin.tail M) (Fin.tail N) (fun j => h j.succ) ≪≫
        (eqToIso (congrArg (obj F Q) (List.ofFn_succ (f := N)))).symm

/-- The empty finite-family comparison is the prefix isomorphism with explicit transports. -/
@[simp]
theorem iso_zero {P Q : C} (e : P ≅ Q) (M N : Fin 0 → D) (h : ∀ j, M j ≅ N j) :
    iso F e M N h =
      eqToIso (congrArg (obj F P) (List.ofFn_zero (f := M))) ≪≫ e ≪≫
        (eqToIso (congrArg (obj F Q) (List.ofFn_zero (f := N)))).symm := rfl

/-- At a successor, transport the lists and recurse on the tail using the binary comparison. -/
@[simp]
theorem iso_succ {n : ℕ} {P Q : C} (e : P ≅ Q) (M N : Fin (n + 1) → D)
    (h : ∀ j, M j ≅ N j) :
    iso F e M N h =
      eqToIso (congrArg (obj F P) (List.ofFn_succ (f := M))) ≪≫
        iso F ((Functor.uncurry.obj F).mapIso (Iso.prod e (h 0)))
          (Fin.tail M) (Fin.tail N) (fun j => h j.succ) ≪≫
        (eqToIso (congrArg (obj F Q) (List.ofFn_succ (f := N)))).symm := rfl

private theorem factorIso_hom {P Q : C} {M N : D} (e : P ≅ Q) (h : M ≅ N) :
    ((Functor.uncurry.obj F).mapIso (Iso.prod e h)).hom =
      (F.map e.hom).app M ≫ (F.obj Q).map h.hom := rfl

private theorem factorIso_square {P Q P' Q' : C} {M N : D}
    (f : P ⟶ P') (g : Q ⟶ Q') (e : P ≅ Q) (e' : P' ≅ Q') (h : M ≅ N)
    (hprefix : f ≫ e'.hom = e.hom ≫ g) :
    (F.map f).app M ≫ ((Functor.uncurry.obj F).mapIso (Iso.prod e' h)).hom =
      ((Functor.uncurry.obj F).mapIso (Iso.prod e h)).hom ≫ (F.map g).app N := by
  rw [factorIso_hom, factorIso_hom]
  let G : C ⥤ C := F.flip.obj M
  have hs : (F.map f).app M ≫ (F.map e'.hom).app M =
      (F.map e.hom).app M ≫ (F.map g).app M := by
    change G.map f ≫ G.map e'.hom = G.map e.hom ≫ G.map g
    rw [← G.map_comp, hprefix, G.map_comp]
  have hn : (F.obj Q).map h.hom ≫ (F.map g).app N =
      (F.map g).app M ≫ (F.obj Q').map h.hom := (F.map g).naturality h.hom
  calc
    (F.map f).app M ≫ ((F.map e'.hom).app M ≫ (F.obj Q').map h.hom) =
        ((F.map f).app M ≫ (F.map e'.hom).app M) ≫ (F.obj Q').map h.hom :=
      (Category.assoc _ _ _).symm
    _ = ((F.map e.hom).app M ≫ (F.map g).app M) ≫ (F.obj Q').map h.hom :=
      congrArg (fun a => a ≫ (F.obj Q').map h.hom) hs
    _ = (F.map e.hom).app M ≫ ((F.map g).app M ≫ (F.obj Q').map h.hom) :=
      Category.assoc _ _ _
    _ = (F.map e.hom).app M ≫ ((F.obj Q).map h.hom ≫ (F.map g).app N) :=
      congrArg (fun a => (F.map e.hom).app M ≫ a) hn.symm
    _ = ((F.map e.hom).app M ≫ (F.obj Q).map h.hom) ≫ (F.map g).app N :=
      (Category.assoc _ _ _).symm

private theorem square_transport {P Q P' Q' R S R' S' : C}
    (eP : P ≅ R) (eQ : Q ≅ S) (eP' : P' ≅ R') (eQ' : Q' ≅ S')
    (f : P ⟶ P') (g : Q ⟶ Q') (a : R ⟶ R') (b : S ⟶ S')
    (u : R ≅ S) (u' : R' ≅ S')
    (hf : f ≫ eP'.hom = eP.hom ≫ a) (hg : g ≫ eQ'.hom = eQ.hom ≫ b)
    (hsquare : a ≫ u'.hom = u.hom ≫ b) :
    f ≫ (eP' ≪≫ u' ≪≫ eQ'.symm).hom =
      (eP ≪≫ u ≪≫ eQ.symm).hom ≫ g := by
  have hf' : eP.hom ≫ a ≫ eP'.inv = f := by
    calc
      _ = (eP.hom ≫ a) ≫ eP'.inv := (Category.assoc _ _ _).symm
      _ = (f ≫ eP'.hom) ≫ eP'.inv := congrArg (fun t => t ≫ eP'.inv) hf.symm
      _ = f := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hg' : eQ.hom ≫ b ≫ eQ'.inv = g := by
    calc
      _ = (eQ.hom ≫ b) ≫ eQ'.inv := (Category.assoc _ _ _).symm
      _ = (g ≫ eQ'.hom) ≫ eQ'.inv := congrArg (fun t => t ≫ eQ'.inv) hg.symm
      _ = g := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have sq : CommSq a u.hom u'.hom b := ⟨hsquare⟩
  have ht := (sq.homCongr eP.symm eP'.symm eQ.symm eQ'.symm).w
  change (eP.hom ≫ a ≫ eP'.inv) ≫ (eP'.hom ≫ u'.hom ≫ eQ'.inv) =
    (eP.hom ≫ u.hom ≫ eQ.inv) ≫ (eQ.hom ≫ b ≫ eQ'.inv) at ht
  rw [hf', hg'] at ht
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using ht

/-- For a bifunctor `F : C ⥤ D ⥤ C`, let `f : P → P′`, `g : Q → Q′`,
`e : P ≅ Q` and `e′ : P′ ≅ Q′` satisfy `f ≫ e′.hom = e.hom ≫ g`.
Fix ordered families `M`, `N : Fin n → D` and isomorphisms
`h(j) : M(j) ≅ N(j)`. The corresponding square between the folds
commutes: the folded map of `f` followed by the fold isomorphism from
`e′` equals the fold isomorphism from `e` followed by the folded map of `g`. -/
theorem iso_naturality {n : ℕ} {P Q P' Q' : C}
    (f : P ⟶ P') (g : Q ⟶ Q') (e : P ≅ Q) (e' : P' ≅ Q')
    (M N : Fin n → D) (h : ∀ j, M j ≅ N j)
    (hprefix : f ≫ e'.hom = e.hom ≫ g) :
    map F f (List.ofFn M) ≫ (iso F e' M N h).hom =
      (iso F e M N h).hom ≫ map F g (List.ofFn N) := by
  induction n generalizing P Q P' Q' with
  | zero =>
    let eP := eqToIso (congrArg (obj F P) (List.ofFn_zero (f := M)))
    let eQ := eqToIso (congrArg (obj F Q) (List.ofFn_zero (f := N)))
    let eP' := eqToIso (congrArg (obj F P') (List.ofFn_zero (f := M)))
    let eQ' := eqToIso (congrArg (obj F Q') (List.ofFn_zero (f := N)))
    have hf : map F f (List.ofFn M) ≫ eP'.hom = eP.hom ≫ f :=
      map_eqToHom F f (List.ofFn_zero (f := M))
    have hg : map F g (List.ofFn N) ≫ eQ'.hom = eQ.hom ≫ g :=
      map_eqToHom F g (List.ofFn_zero (f := N))
    change map F f (List.ofFn M) ≫ (eP' ≪≫ e' ≪≫ eQ'.symm).hom =
      (eP ≪≫ e ≪≫ eQ.symm).hom ≫ map F g (List.ofFn N)
    exact square_transport eP eQ eP' eQ' (map F f (List.ofFn M))
      (map F g (List.ofFn N)) f g e e' hf hg hprefix
  | succ n ih =>
    let Mt := Fin.tail M
    let Nt := Fin.tail N
    let ht := fun j : Fin n => h j.succ
    let a := (F.map f).app (M 0)
    let b := (F.map g).app (N 0)
    let u := (Functor.uncurry.obj F).mapIso (Iso.prod e (h 0))
    let u' := (Functor.uncurry.obj F).mapIso (Iso.prod e' (h 0))
    let eP := eqToIso (congrArg (obj F P) (List.ofFn_succ (f := M)))
    let eQ := eqToIso (congrArg (obj F Q) (List.ofFn_succ (f := N)))
    let eP' := eqToIso (congrArg (obj F P') (List.ofFn_succ (f := M)))
    let eQ' := eqToIso (congrArg (obj F Q') (List.ofFn_succ (f := N)))
    have hf : map F f (List.ofFn M) ≫ eP'.hom = eP.hom ≫ map F a (List.ofFn Mt) :=
      map_eqToHom F f (List.ofFn_succ (f := M))
    have hg : map F g (List.ofFn N) ≫ eQ'.hom = eQ.hom ≫ map F b (List.ofFn Nt) :=
      map_eqToHom F g (List.ofFn_succ (f := N))
    have hs := ih a b u u' Mt Nt ht (factorIso_square F f g e e' (h 0) hprefix)
    change map F f (List.ofFn M) ≫
        (eP' ≪≫ iso F u' Mt Nt ht ≪≫ eQ'.symm).hom =
      (eP ≪≫ iso F u Mt Nt ht ≪≫ eQ.symm).hom ≫ map F g (List.ofFn N)
    exact square_transport eP eQ eP' eQ' (map F f (List.ofFn M))
      (map F g (List.ofFn N)) (map F a (List.ofFn Mt)) (map F b (List.ofFn Nt))
      (iso F u Mt Nt ht) (iso F u' Mt Nt ht) hf hg hs

end CategoryTheory.Functor.BifunctorFold
