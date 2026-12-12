/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.Reduced
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import MathlibExt.Topology.Category.TopCat.SpherePointed
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.Suspension
import MathlibExt.Topology.Category.TopCat.Suspension.Sphere

/-!
# Homology of a product with a sphere

Taking the product of pairs with a fixed space preserves the homotopy, exactness and excision
axioms. Apply the pointed splitting and suspension isomorphism to this new theory. Its
coefficient at a point is the homology of the fixed factor, not the homology of a point in
the original theory. All degree shifts below use integers unless marked as natural numbers.

Reference: A. Hatcher, *Algebraic Topology*, author's online edition
(https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.B, Example 3B.3, pp. 271–272.
-/

open CategoryTheory Limits MonoidalCategory TopPair HomologyTheoryData AlgebraicTopology
open scoped MonoidalCategory

universe w u v

noncomputable section

namespace AlgebraicTopology.SphereProduct

variable (X : TopCat.{w})

-- Apply the theory to X times a pair. The new coefficient object is H_n(X × pt),
-- and need not vanish away from degree zero.
private def pairs : TopPair.{w} ⥤ TopPair.{w} where
  obj P := TopPair.of (X ◁ P.map) ((Topology.IsEmbedding.id (X := X)).prodMap P.isEmbedding_map)
  map {P Q} f := TopPair.ofHom (X ◁ TopPair.Hom.fst f) (X ◁ TopPair.Hom.snd f) (by
    apply TopCat.hom_ext; ext z
    exact congrArg (Prod.mk z.1) (ConcreteCategory.congr_hom f.hom.w z.2))

private def emptyIso (Y : TopCat.{w}) :
    TopPair.ofTopCat (X ⊗ Y) ≅ (pairs X).obj (TopPair.ofTopCat Y) :=
  MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.empty (X := PEmpty.{w + 1}) (Y := X × PEmpty.{w + 1})))
    (Iso.refl _) (by
    apply TopCat.hom_ext; ext z; exact (z : PEmpty.{w + 1}).elim)
variable {C : Type u} [Category.{v} C] [Abelian C] (E : HomologyTheoryData.{w} C)

private def productTheory : HomologyTheoryData.{w} C where
  H n := tensorLeft X ⋙ E.H n
  Hₚ n := pairs X ⋙ E.Hₚ n
  iso n := NatIso.ofComponents (fun Y ↦ (E.iso n).app (X ⊗ Y) ≪≫ (E.Hₚ n).mapIso (emptyIso X Y)) (by
    intro Y Z f
    change (E.H n).map (X ◁ f) ≫ (E.iso n).hom.app _ ≫ (E.Hₚ n).map _ =
      ((E.iso n).hom.app _ ≫ (E.Hₚ n).map _) ≫ (E.Hₚ n).map _
    rw [← Category.assoc, (E.iso n).hom.naturality, Category.assoc, Category.assoc]
    congr 1; rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]; congr 1)
  δ i j := {
    app P := (E.δ i j).app ((pairs X).obj P)
    naturality _ _ f := (E.δ i j).naturality ((pairs X).map f) }
  shape_δ i j hij := by ext P; change (E.δ i j).app _ = 0; rw [E.shape_δ i j hij]; rfl

private lemma rel (n : ℤ) (P : TopPair.{w}) :
    (productTheory X E).toRelative n P = E.toRelative n ((pairs X).obj P) := by
  change ((E.iso n).hom.app _ ≫ (E.Hₚ n).map _) ≫ (E.Hₚ n).map _ =
    (E.iso n).hom.app _ ≫ (E.Hₚ n).map _
  rw [Category.assoc, ← Functor.map_comp]; congr 2
  ext z <;> first | rfl | exact (z : PEmpty.{w + 1}).elim

private instance product_exact [E.IsExact] : (productTheory X E).IsExact where
  exact_pairSequence n P := by
    change (ComposableArrows.mk₄ _ _ ((productTheory X E).toRelative _ P) _).Exact
    rw [rel]; exact IsExact.exact_pairSequence (E := E) n ((pairs X).obj P)

private def prodHomotopy {P Q : TopPair.{w}} {f g : P ⟶ Q} (H : TopPair.Homotopy f g) :
    TopPair.Homotopy ((pairs X).map f) ((pairs X).map g) where
  fst := (ContinuousMap.Homotopy.refl (ContinuousMap.id X)).prodMap H.fst
  snd := (ContinuousMap.Homotopy.refl (ContinuousMap.id X)).prodMap H.snd
  w := by apply TopCat.hom_ext; ext z; exact congrArg (Prod.mk z.1.1) (H.w_apply (z.1.2, z.2))

private instance product_homotopyInvariant [E.IsHomotopyInvariant] :
    (productTheory X E).IsHomotopyInvariant where
  map_eq_of_homotopy H n := E.map_eq_of_homotopy (prodHomotopy X H) n

private def pre (X Y : TopCat.{w}) (A : Set Y) : Set (X × Y) := {p | p.2 ∈ A}

private def splitSub {Y : TopCat.{w}} (A : Set Y) : X × ↥A ≃ₜ ↥(pre X Y A) where
  toFun p := ⟨(p.1, p.2.val), p.2.property⟩
  invFun p := (p.val.1, ⟨p.val.2, p.property⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _)

private def excSrc (Y : TopCat.{w}) (A B : Set Y) :
    (pairs X).obj (excisionSource Y A B) ≅ excisionSource (X ⊗ Y) (pre X Y A) (pre X Y B) :=
  MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo (splitSub X (A ∩ B)))
    (TopCat.isoOfHomeo (splitSub X B)) rfl

private def excTgt (Y : TopCat.{w}) (A : Set Y) :
    (pairs X).obj (excisionTarget Y A) ≅ excisionTarget (X ⊗ Y) (pre X Y A) :=
  MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo (splitSub X A)) (Iso.refl _) (by rfl)

private instance product_excisive [E.IsExcisive] : (productTheory X E).IsExcisive where
  isIso_map_excision n Y A B h := by
    have hint (L : Set Y) : pre X Y (interior L) ⊆ interior (pre X Y L) :=
      ((isOpen_interior (s := L)).preimage (continuous_snd : Continuous (Prod.snd : X × Y → Y)))
        |>.subset_interior_iff.mpr (fun z hz ↦ interior_subset (s := L) (a := z.2) hz)
    have h' : (Set.univ : Set (X × Y)) ⊆ interior (pre X Y A) ∪ interior (pre X Y B) :=
      fun z _ ↦ (h (Set.mem_univ z.2)).imp (fun hx ↦ hint A hx) (fun hx ↦ hint B hx)
    let m := excisionHom (X ⊗ Y) (pre X Y A) (pre X Y B)
    let _ : IsIso ((E.Hₚ n).map m) := IsExcisive.isIso_map_excision n _ _ _ h'
    have he : (pairs X).map (excisionHom Y A B) =
        (excSrc X Y A B).hom ≫ m ≫ (excTgt X Y A).inv := by ext <;> rfl
    change IsIso ((E.Hₚ n).map ((pairs X).map _))
    rw [he, Functor.map_comp, Functor.map_comp]; infer_instance


private abbrev S₀ := TopCat.sphere.{w} 0
private abbrev pt := TopCat.of PUnit.{w + 1}
private abbrev north : S₀.{w} := ULift.up (northPt 0)
private abbrev south : S₀.{w} := ULift.up (southPt 0)
private abbrev A₀ : Set S₀.{w} := {north}
private abbrev B₀ : Set S₀.{w} := {south}

private lemma two (z : S₀.{w}) : z = north ∨ z = south := by
  cases h : sphereZeroHomeoBool z
  · exact .inr (sphereZeroHomeoBool.injective (h.trans sphereZeroHomeoBool_southPt.{w}.symm))
  · exact .inl (sphereZeroHomeoBool.injective (h.trans sphereZeroHomeoBool_northPt.{w}.symm))

private def zeroSrc : TopPair.ofTopCat pt.{w} ≅ excisionSource S₀ A₀ B₀ := by
  let _ : IsEmpty ↥(A₀.{w} ∩ B₀.{w}) := ⟨fun z ↦ northPt_ne_southPt 0
    (congrArg ULift.down ((Set.mem_singleton_iff.mp z.2.1).symm.trans
      (Set.mem_singleton_iff.mp z.2.2)))⟩
  exact MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.empty (X := PEmpty.{w + 1}) (Y := ↥(A₀ ∩ B₀))))
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique (X := PUnit.{w + 1}) (Y := ↥B₀)))
    (by apply TopCat.hom_ext; ext z; exact (z : PEmpty.{w + 1}).elim)

private def zeroTgt : PointedTopCat.pointedPair.obj (TopCat.pointedSphere.{w} 0) ≅
    excisionTarget S₀ A₀ :=
  MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique (X := PUnit.{w + 1}) (Y := ↥A₀)))
    (Iso.refl _) (by
      apply TopCat.hom_ext; ext z
      exact Set.mem_singleton_iff.mp
        (Homeomorph.homeomorphOfUnique (X := PUnit.{w + 1}) (Y := ↥A₀) z).property)

-- Include the other point into the zero-sphere relative to its basepoint. This map
-- is excision, up to the two displayed isomorphisms of pairs.
private def zeroLeg : TopPair.ofTopCat pt.{w} ⟶
    PointedTopCat.pointedPair.obj (TopCat.pointedSphere 0) :=
  zeroSrc.hom ≫ excisionHom S₀ A₀ B₀ ≫ zeroTgt.inv

private instance zeroLegIso [E.IsExcisive] (n : ℤ) : IsIso ((E.Hₚ n).map zeroLeg.{w}) := by
  have hc : (Set.univ : Set S₀.{w}) ⊆ interior A₀ ∪ interior B₀ := by
    rw [(isOpen_discrete A₀).interior_eq, (isOpen_discrete B₀).interior_eq]; intro z _; exact two z
  let _ : IsIso ((E.Hₚ n).map (excisionHom S₀ A₀ B₀)) := IsExcisive.isIso_map_excision n _ _ _ hc
  simp only [zeroLeg, Functor.map_comp]; infer_instance

private def sphereStep (E : HomologyTheoryData.{w} C) [E.IsExact] [E.IsHomotopyInvariant]
    [E.IsExcisive] (m : ℕ) (n : ℤ) :
    (E.reducedH n).obj (TopCat.pointedSphere (m + 1)) ≅
      (E.reducedH (n - 1)).obj (TopCat.pointedSphere m) :=
  ((E.reducedH n).mapIso (TopCat.suspensionSpherePointedIso m)).symm ≪≫
    (IsExact.reducedSuspensionNatIso E n).app (TopCat.pointedSphere m)

-- Reduce the pointed sphere one suspension at a time; the base case uses the south point.
private def shift [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (m : ℕ) (n : ℤ) :
    (E.reducedH n).obj (TopCat.pointedSphere m) ≅ E.coefficientObject (n - m) := by
  induction m generalizing n with
  | zero =>
    exact (asIso ((E.Hₚ n).map zeroLeg)).symm ≪≫ ((E.iso n).app pt).symm ≪≫
      eqToIso (by simp [coefficientObject])
  | succ m ih =>
    exact sphereStep E m n ≪≫ ih (n - 1) ≪≫
      eqToIso (congrArg E.coefficientObject (by omega))

private def total [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (k : ℕ) (n : ℤ) :
    (E.H n).obj (X ⊗ TopCat.sphere k) ≅ (E.H n).obj X ⊞ (E.H (n - k)).obj X :=
  IsExact.homologyIsoCoefficientBiprodReduced (productTheory X E) n (TopCat.pointedSphere k) ≪≫
    biprod.mapIso ((E.H n).mapIso (ρ_ X))
      (shift (productTheory X E) k n ≪≫ (E.H (n - k)).mapIso (ρ_ X))

-- A map on the fixed factor gives a morphism of the product theories.
private def pairMap {X Y : TopCat.{w}} (f : X ⟶ Y) (P : TopPair.{w}) :
    (pairs X).obj P ⟶ (pairs Y).obj P :=
  TopPair.ofHom (f ▷ P.fst) (f ▷ P.snd) rfl

private def along {X Y : TopCat.{w}} (f : X ⟶ Y) : productTheory X E ⟶ productTheory Y E where
  hom n := {
    app Z := (E.H n).map (f ▷ Z)
    naturality Z W g := by
      change (E.H n).map (X ◁ g) ≫ _ = _ ≫ (E.H n).map (Y ◁ g)
      rw [← Functor.map_comp, ← Functor.map_comp]; rfl }
  homₚ n := {
    app P := (E.Hₚ n).map (pairMap f P)
    naturality P Q g := by
      change (E.Hₚ n).map ((pairs X).map g) ≫ _ = _ ≫ (E.Hₚ n).map ((pairs Y).map g)
      rw [← Functor.map_comp, ← Functor.map_comp]; congr 1 }
  iso_comm n := by
    ext Z
    change ((E.iso n).hom.app _ ≫ (E.Hₚ n).map _) ≫ (E.Hₚ n).map _ =
      (E.H n).map _ ≫ (E.iso n).hom.app _ ≫ (E.Hₚ n).map _
    rw [← Category.assoc ((E.H n).map _), (E.iso n).hom.naturality, Category.assoc, Category.assoc]
    congr 1
    rw [Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp]; congr 1
    ext z <;> first | rfl | exact (z : PEmpty.{w + 1}).elim
  w i j := by ext P; exact ((E.δ i j).naturality (pairMap f P)).symm
private abbrev rmap {E F : HomologyTheoryData.{w} C} (φ : E ⟶ F) (m : ℕ) (n : ℤ) :=
  (φ.homₚ n).app (PointedTopCat.pointedPair.obj (TopCat.pointedSphere m))
private abbrev cmap {E F : HomologyTheoryData.{w} C} (φ : E ⟶ F) (n : ℤ) := (φ.hom n).app pt

private lemma step_comm {E F : HomologyTheoryData.{w} C} [E.IsExact]
    [E.IsHomotopyInvariant] [E.IsExcisive]
    [F.IsExact] [F.IsHomotopyInvariant] [F.IsExcisive] (φ : E ⟶ F) (m : ℕ) (n : ℤ) :
    rmap φ (m + 1) n ≫ (sphereStep F m n).hom = (sphereStep E m n).hom ≫ rmap φ m (n - 1) := by
  let e := TopCat.suspensionSpherePointedIso.{w} m
  let a := PointedTopCat.pointedPair.map e.inv
  change _ ≫ (F.Hₚ n).map a ≫ _ = ((E.Hₚ n).map a ≫ _) ≫ _
  rw [← Category.assoc, ← (φ.homₚ n).naturality a, Category.assoc, Category.assoc]
  exact congrArg ((E.Hₚ n).map a ≫ ·)
    (IsExact.reducedSuspensionNatIso_hom_naturality_theory φ n (TopCat.pointedSphere m))

private lemma castSquare {E F : HomologyTheoryData.{w} C} (φ : E ⟶ F) {k j : ℤ} (h : k = j) :
    CommSq (cmap φ k) (eqToHom (congrArg E.coefficientObject h))
      (eqToHom (congrArg F.coefficientObject h)) (cmap φ j) := by
  subst j; exact ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩

private lemma shiftSquare {E F : HomologyTheoryData.{w} C} [E.IsExact]
    [E.IsHomotopyInvariant] [E.IsExcisive]
    [F.IsExact] [F.IsHomotopyInvariant] [F.IsExcisive] (φ : E ⟶ F) (m : ℕ) (n : ℤ) :
    CommSq (rmap φ m n) (shift E m n).hom (shift F m n).hom (cmap φ (n - m)) := by
  induction m generalizing n with
  | zero =>
    let eE := asIso ((E.Hₚ n).map zeroLeg)
    let eF := asIso ((F.Hₚ n).map zeroLeg)
    have h₁ : CommSq ((φ.homₚ n).app (ofTopCat pt)) eE.hom eF.hom (rmap φ 0 n) :=
      ⟨((φ.homₚ n).naturality zeroLeg).symm⟩
    have h₂ : CommSq (cmap φ n) ((E.iso n).app pt).hom ((F.iso n).app pt).hom
        ((φ.homₚ n).app (ofTopCat pt)) := ⟨(φ.iso_comm_app n pt).symm⟩
    exact h₁.vert_inv.vert_comp (h₂.vert_inv.vert_comp (castSquare φ (by omega : n = n - (0 : ℕ))))
  | succ m ih =>
    have h : CommSq (rmap φ (m + 1) n) (sphereStep E m n).hom (sphereStep F m n).hom
        (rmap φ m (n - 1)) := ⟨step_comm φ m n⟩
    exact h.vert_comp ((ih (n - 1)).vert_comp
      (castSquare φ (by omega : n - 1 - m = n - (m + 1 : ℕ))))

private lemma prodNat {X Y : TopCat.{w}} (f : X ⟶ Y) (n : ℤ) : CommSq
    ((E.H n).map (f ▷ pt)) ((E.H n).map (ρ_ X).hom) ((E.H n).map (ρ_ Y).hom) ((E.H n).map f) := by
  constructor; rw [← Functor.map_comp, ← Functor.map_comp]; rfl

private lemma bipSquare {U U' V V' A A' B B' : C} {p : U ⟶ V} {q : U' ⟶ V'} {a : U ⟶ A} {a' : V ⟶ B}
    {b : U' ⟶ A'} {b' : V' ⟶ B'} {c : A ⟶ B} {d : A' ⟶ B'}
    (h₁ : CommSq p a a' c) (h₂ : CommSq q b b' d) :
    CommSq (biprod.map p q) (biprod.map a b) (biprod.map a' b') (biprod.map c d) := by
  constructor; ext <;> simp [h₁.w, h₂.w]

private lemma total_nat {X Y : TopCat.{w}} (f : X ⟶ Y) [E.IsExact] [E.IsHomotopyInvariant]
    [E.IsExcisive] (k : ℕ) (n : ℤ) :
    (E.H n).map (f ▷ TopCat.sphere k) ≫ (total Y E k n).hom =
      (total X E k n).hom ≫ biprod.map ((E.H n).map f) ((E.H (n - k)).map f) := by
  let φ := along E f
  let P := TopCat.pointedSphere.{w} k
  have h₀ := IsExact.homologyIsoCoefficientBiprodReduced_hom_naturality_theory φ n P
  let h₁ := prodNat E f n
  let h₂ := (shiftSquare φ k n).vert_comp (prodNat E f (n - k))
  exact ((CommSq.mk h₀).vert_comp (bipSquare h₁ h₂)).w

private lemma total_fst [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (k : ℕ) (n : ℤ) :
    (total X E k n).hom ≫ biprod.fst =
      (E.H n).map (CartesianMonoidalCategory.fst X (TopCat.sphere k)) := by
  let e := IsExact.homologyIsoCoefficientBiprodReduced
    (productTheory X E) n (TopCat.pointedSphere k)
  change (e.hom ≫ biprod.map _ _) ≫ biprod.fst = _
  rw [Category.assoc, biprod.map_fst, ← Category.assoc]
  have he := IsExact.homologyIsoCoefficientBiprodReduced_hom_fst
    (productTheory X E) n (TopCat.pointedSphere k)
  rw [show e.hom ≫ biprod.fst = _ from he]
  change (E.H n).map _ ≫ (E.H n).map _ = (E.H n).map _
  rw [← Functor.map_comp]; rfl

private def northSection (k : ℕ) : X ⟶ X ⊗ TopCat.sphere k :=
  (ρ_ X).inv ≫ X ◁ TopCat.sphereBasepoint k

private lemma total_inl [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (k : ℕ) (n : ℤ) :
    biprod.inl ≫ (total X E k n).inv = (E.H n).map (northSection X k) := by
  let P := TopCat.pointedSphere.{w} k
  let T := productTheory X E
  let e := IsExact.homologyIsoCoefficientBiprodReduced T n P
  change biprod.inl ≫ biprod.map _ _ ≫ e.inv = _
  rw [← Category.assoc, biprod.inl_map, Category.assoc]
  have hs : biprod.inl ≫ e.inv = T.subspaceMap n (PointedTopCat.pointedPair.obj P) := by
    change biprod.inl ≫ (IsExact.reducedSplitting T n P).isoBinaryBiproduct.inv = _
    rw [ShortComplex.Splitting.isoBinaryBiproduct_inv, biprod.inl_desc]; rfl
  rw [hs]; exact ((E.H n).map_comp _ _).symm

private def sp : pt.{w} ⟶ S₀ := TopCat.ofHom (ContinuousMap.const _ south)

private lemma zeroLeg_eq : TopPair.incl.map sp.{w} ≫
    TopPair.j (PointedTopCat.pointedPair.obj (TopCat.pointedSphere 0)) = zeroLeg := by
  ext z
  · exact (z : PEmpty.{w + 1}).elim
  · exact (Set.mem_singleton_iff.mp
      (Homeomorph.homeomorphOfUnique (X := PUnit.{w + 1}) (Y := ↥B₀) z).property).symm

set_option backward.isDefEq.respectTransparency false in
private lemma southReduced [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (n : ℤ) :
    (E.H n).map sp ≫ E.toRelative n (PointedTopCat.pointedPair.obj (TopCat.pointedSphere 0)) ≫
      (shift E 0 n).hom =
      eqToHom (congrArg E.coefficientObject (show n = n - (0 : ℕ) by simp)) := by
  let P := PointedTopCat.pointedPair.obj (TopCat.pointedSphere.{w} 0)
  have he : (E.H n).map sp ≫ E.toRelative n P = (E.iso n).hom.app pt ≫ (E.Hₚ n).map zeroLeg := by
    change _ ≫ (E.iso n).hom.app _ ≫ (E.Hₚ n).map _ = _
    rw [← Category.assoc, (E.iso n).hom.naturality, Category.assoc, Functor.comp_map,
      ← Functor.map_comp, zeroLeg_eq]
  rw [← Category.assoc, he, Category.assoc]
  change _ ≫ (E.Hₚ n).map zeroLeg ≫ (asIso ((E.Hₚ n).map zeroLeg)).inv ≫
    ((E.iso n).app pt).inv ≫ _ = _
  let a := asIso ((E.Hₚ n).map zeroLeg.{w})
  let b := (E.iso n).app pt.{w}
  change b.hom ≫ a.hom ≫ a.inv ≫ b.inv ≫ _ = _
  rw [a.hom_inv_id_assoc, b.hom_inv_id_assoc]; rfl

set_option backward.isDefEq.respectTransparency false in
private lemma southSnd [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (n : ℤ) :
    (E.H n).map ((ρ_ X).inv ≫ X ◁ sp) ≫ (total X E 0 n).hom ≫ biprod.snd =
      eqToHom (congrArg (fun j ↦ (E.H j).obj X) (show n = n - (0 : ℕ) by simp)) := by
  let T := productTheory X E
  let P := TopCat.pointedSphere.{w} 0
  let h := IsExact.homologyIsoCoefficientBiprodReduced_hom_snd T n P
  let red := (shift T 0 n).hom
  let v := (E.H (n - (0 : ℕ))).map (ρ_ X).hom
  change _ ≫ (_ ≫ biprod.map _ (red ≫ v)) ≫ biprod.snd = _
  rw [Functor.map_comp, Category.assoc, Category.assoc, biprod.map_snd,
    ← Category.assoc _ biprod.snd]
  refine (congrArg (fun t ↦ (E.H n).map (ρ_ X).inv ≫ (T.H n).map sp ≫ t ≫ red ≫ v) h).trans ?_
  change _ ≫ (T.H n).map sp ≫ T.toRelative n (PointedTopCat.pointedPair.obj P) ≫ red ≫ v = _
  have hs := southReduced T n
  rw [← Category.assoc (T.toRelative n (PointedTopCat.pointedPair.obj P)),
    ← Category.assoc ((T.H n).map sp)]
  refine (congrArg (fun t ↦ (E.H n).map (ρ_ X).inv ≫ t ≫ v) hs).trans ?_
  have liftUnitor (j l : ℤ) (hj : j = l) :
      (E.H j).map (ρ_ X).inv ≫ eqToHom (congrArg T.coefficientObject hj) ≫ (E.H l).map (ρ_ X).hom =
        eqToHom (congrArg (fun q ↦ (E.H q).obj X) hj) := by
    subst l; change _ ≫ 𝟙 _ ≫ _ = 𝟙 _
    rw [Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id, (E.H j).map_id]
  exact liftUnitor n _ (by simp)

private abbrev ZH (R : AddCommGrpCat.{w}) (z : ℤ) :=
  singularHomologyIntFunctor.{w} AddCommGrpCat.{w} R z
private abbrev NH (R : AddCommGrpCat.{w}) (n : ℕ) :=
  (singularHomologyFunctor.{w} AddCommGrpCat.{w} n).obj R

/-- **Natural homology splitting for products with a sphere.**
For an integer-graded homology theory satisfying exactness, homotopy invariance and excision,
$E_n(X\times S^k)$ is naturally isomorphic in $X$ to $E_n(X)\oplus E_{n-k}(X)$ for every
$k\ge0$ and integer $n$. The target is the pointwise biproduct in the abelian target category.
There is no dimension axiom or CW hypothesis on $X$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for ordinary integral homology of a
CW product with a sphere. The extension to the stated theories and spaces is derived here. -/
public def splitting [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (k : ℕ) (n : ℤ) :
    tensorRight (TopCat.sphere.{w} k) ⋙ E.H n ≅ (pointwiseBinaryBicone (E.H n) (E.H (n - k))).pt :=
  NatIso.ofComponents (fun X ↦ total X E k n) (fun f ↦ total_nat E f k n)

private def pointwiseIso {J : Type*} [Category J] {U V U' V' : J ⥤ C} (a : U ≅ V) (b : U' ≅ V') :
    (pointwiseBinaryBicone U U').pt ≅ (pointwiseBinaryBicone V V').pt :=
  NatIso.ofComponents (fun j ↦ biprod.mapIso (a.app j) (b.app j)) (fun f ↦
    (bipSquare (CommSq.mk (a.hom.naturality f)) (CommSq.mk (b.hom.naturality f))).w)

private def singNat (R : AddCommGrpCat.{w}) (k n : ℕ) :
    tensorRight (TopCat.sphere.{w} k) ⋙ NH R n ≅
      (pointwiseBinaryBicone (NH R n) (ZH R ((n : ℤ) - k))).pt :=
  let q := singularHomologyNatToIntIso.{w} AddCommGrpCat.{w} R n
  Functor.isoWhiskerLeft _ q.symm ≪≫
    splitting (singularHomologyIntData.{w} AddCommGrpCat.{w} R) k n ≪≫ pointwiseIso q (Iso.refl _)

set_option backward.isDefEq.respectTransparency false in
private lemma singular_fst (R : AddCommGrpCat.{w}) (k n : ℕ) :
    (singNat R k n).hom.app X ≫ biprod.fst =
      (NH R n).map (CartesianMonoidalCategory.fst X (TopCat.sphere k)) := by
  let q := singularHomologyNatToIntIso.{w} AddCommGrpCat.{w} R n
  let p := CartesianMonoidalCategory.fst X (TopCat.sphere k)
  let T := singularHomologyIntData.{w} AddCommGrpCat.{w} R
  change (q.inv.app _ ≫ (total X T k n).hom ≫ biprod.map _ _) ≫ biprod.fst = _
  rw [Category.assoc, Category.assoc, biprod.map_fst, ← Category.assoc (total X T k n).hom,
    total_fst]
  change q.inv.app _ ≫ (ZH R n).map p ≫ q.hom.app X = _
  rw [← Category.assoc, ← q.inv.naturality p, Category.assoc]
  exact (congrArg ((NH R n).map p ≫ ·) ((q.app X).inv_hom_id)).trans (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
private lemma below (R : AddCommGrpCat.{w}) {k n : ℕ} (hn : n < k) :
    IsIso ((NH R n).map (CartesianMonoidalCategory.fst X (TopCat.sphere k))) := by
  let U := (NH R n).obj X
  let V := (ZH R ((n : ℤ) - k)).obj X
  have hz : IsZero V := isZero_singularHomologyIntFunctor_of_neg AddCommGrpCat R _ (by omega) X
  have : IsIso (biprod.fst : U ⊞ V ⟶ U) := ⟨⟨biprod.inl, by
    apply biprod.hom_ext
    · simp
    · exact hz.eq_of_tgt _ _, biprod.inl_fst⟩⟩
  rw [← singular_fst X R k n]; infer_instance

/-- **The first sphere-product coordinate is projection.**
In the sphere-product splitting for an exact, homotopy-invariant, excisive homology theory,
the first coordinate in degree $n$ is induced by the map $X\times S^k\to X$ forgetting the
sphere coordinate.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for the unshifted cellular summand.
Its projection formula for the theory-level splitting is derived here. -/
public theorem splitting_fst [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (k : ℕ) (n : ℤ) :
    (splitting E k n).hom.app X ≫ biprod.fst =
      (E.H n).map (CartesianMonoidalCategory.fst X (TopCat.sphere k)) := total_fst X E k n

/-- **The north-pole section includes the unshifted homology summand.**
For the sphere-product splitting of an exact, homotopy-invariant, excisive homology theory,
the map in degree $n$ induced by $x\mapsto(x,\mathrm{north})$ is inclusion of the first
summand followed by the inverse splitting. This also fixes the chosen section for $S^0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for the contribution of the sphere's
zero-cell. The north-pole convention and the generalized formula are derived here. -/
public theorem inl_splitting_inv [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive]
    (k : ℕ) (n : ℤ) : biprod.inl ≫ (splitting E k n).inv.app X =
      (E.H n).map ((ρ_ X).inv ≫ X ◁ TopCat.sphereBasepoint k) := total_inl X E k n

/-- **The second coordinate of the south section at the zero-sphere.**
For an exact, homotopy-invariant, excisive homology theory, the south section of
$X\times S^0$ induces the identity on its second degree-$n$ coordinate after the
identification $n-0=n$. Here $S^0$ is pointed at its north pole.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for the product decomposition.
The zero-sphere coordinate with the other point as relative generator is derived here. -/
public theorem south_zero_snd [E.IsExact] [E.IsHomotopyInvariant] [E.IsExcisive] (n : ℤ) :
    (E.H n).map ((ρ_ X).inv ≫ X ◁ TopCat.ofHom
        (ContinuousMap.const PUnit.{w + 1} (ULift.up.{w, 0} (southPt 0)))) ≫
      (splitting E 0 n).hom.app X ≫ biprod.snd =
        eqToHom (congrArg (fun j ↦ (E.H j).obj X) (show n = n - (0 : ℕ) by simp)) :=
  southSnd X E n

/-- **Ordinary singular homology of a product with a sphere.**
For every space $X$, abelian coefficient group $G$, and $k,m\ge0$, there is an isomorphism
$H_{k+m}(X\times S^k;G)\cong H_{k+m}(X;G)\oplus H_m(X;G)$, natural in maps of $X$.
Both summands here are the usual nonnegatively indexed singular homology groups.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for the integral homology of a CW
product with a sphere. Arbitrary spaces and abelian coefficients are a derived extension. -/
public def singularSplitting (R : AddCommGrpCat.{w}) (k m : ℕ) :
    tensorRight (TopCat.sphere.{w} k) ⋙
      (singularHomologyFunctor.{w} AddCommGrpCat.{w} (k + m)).obj R ≅
      (pointwiseBinaryBicone ((singularHomologyFunctor.{w} AddCommGrpCat.{w} (k + m)).obj R)
        ((singularHomologyFunctor.{w} AddCommGrpCat.{w} m).obj R)).pt :=
  singNat R k _ ≪≫ pointwiseIso (Iso.refl _)
    (eqToIso (congrArg (ZH R) (by omega : ((k + m : ℕ) : ℤ) - k = m)) ≪≫
      singularHomologyNatToIntIso.{w} AddCommGrpCat.{w} R m)

/-- **The projection below the sphere dimension is a homology isomorphism.**
For any abelian coefficient group and any space $X$, projection $X\times S^k\to X$ induces
an isomorphism on ordinary singular homology in every degree $0\le n<k$. In this range there
is no shifted summand: its degree is negative, not degree zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=280),
author's online edition, §3.B, Example 3B.3, pp. 271–272, for the integral splitting with
the second chain complex shifted up by $k$. The projection and coefficient form is derived here. -/
public theorem isIso_projection_of_lt (R : AddCommGrpCat.{w}) {k n : ℕ} (hn : n < k) :
    IsIso (((singularHomologyFunctor.{w} AddCommGrpCat.{w} n).obj R).map
      (CartesianMonoidalCategory.fst X (TopCat.sphere k))) := below X R hn

end AlgebraicTopology.SphereProduct

end
