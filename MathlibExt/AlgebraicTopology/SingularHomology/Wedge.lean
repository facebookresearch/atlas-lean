/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.GoodPair
public import MathlibExt.AlgebraicTopology.SingularHomology.ReducedNatToInt
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.Reduced
public import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Reduced singular homology of a wedge of good pointed spaces

Use the quotient topology on the wedge. The disjoint union of the basepoint neighborhoods
retracts onto the basepoints. The good-pair quotient theorem and additivity for disjoint
unions of pairs then identify the inclusions as the summand maps in reduced homology.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  “Wedge Sum”, p. 10; §2.1, Corollary 2.25, p. 126; §2.2, p. 153 (coefficients).
  Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set Topology Filter
open scoped unitInterval

universe u

namespace AlgebraicTopology

variable {J : Type u} (Y : J → PointedTopCat.{u})

private abbrev unionSpace := TopCat.of (Σ j, (Y j).right)
private abbrev marks : Set (unionSpace Y) := {x | x.2 = (Y x.1).hom PUnit.unit}

private def pieces {T : J → Type u} [∀ j, TopologicalSpace (T j)] (U : ∀ j, Set (T j)) :
    (Σ j, U j) ≃ₜ {x : Σ j, T j // x.2 ∈ U x.1} :=
  let e : (Σ j, U j) ≃ {x : Σ j, T j // x.2 ∈ U x.1} :=
    ⟨fun ⟨j, x⟩ => ⟨⟨j, x.val⟩, x.property⟩, fun ⟨⟨j, x⟩, hx⟩ => ⟨j, x, hx⟩,
      fun ⟨_, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
  e.toHomeomorphOfIsInducing (((isEmbedding_sigmaMap (f₁ := id) Function.injective_id).mpr
    (fun j => (IsEmbedding.subtypeVal (p := (· ∈ U j))))).codRestrict
    {x : Σ j, T j | x.2 ∈ U x.1} (fun x => x.2.property) |>.isInducing)

private theorem goodMarks [Nonempty J] (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _)) :
    IsGoodPair (marks Y) := by
  classical
  choose V hV F h0 h1 hfix using fun j => (hg j).2.2
  let A : Set (unionSpace Y) := {x | x.2 ∈ V x.1}
  have hN : A ∈ 𝓝ˢ (marks Y) := mem_nhdsSet_iff_exists.mpr
    ⟨{x | x.2 ∈ interior (V x.1)}, isOpen_sigma_iff.mpr fun j => isOpen_interior (s := V j),
      fun x hx => (subset_interior_iff_mem_nhdsSet.mpr (hV x.1)) hx,
      fun x hx => (interior_subset (s := V x.1)) hx⟩
  let i := Classical.arbitrary J
  refine ⟨⟨⟨i, (Y i).hom PUnit.unit⟩, rfl⟩, isClosed_sigma_iff.mpr (fun j => (hg j).2.1),
    A, hN, ?_⟩
  let e := pieces V
  let φ : (Σ j, (V j) × I) → (Σ j, V j) := fun ⟨j, z⟩ => ⟨j, F j z⟩
  have cont : Continuous φ := continuous_sigma fun j => continuous_sigmaMk.comp (F j).continuous
  let H : C(A × I, A) := ⟨_, e.continuous.comp (cont.comp (Homeomorph.sigmaProdDistrib
    (X := fun j => V j) (Y := I)).continuous |>.comp (e.symm.prodCongr (.refl I)).continuous)⟩
  refine ⟨H, ?_, ?_, ?_⟩
  · rintro ⟨⟨j, x⟩, hx⟩
    exact congrArg (fun v : V j => e ⟨j, v⟩) (h0 j ⟨x, hx⟩)
  · rintro ⟨⟨j, x⟩, hx⟩
    exact h1 j ⟨x, hx⟩
  · rintro ⟨⟨j, x⟩, hx⟩ hb t
    exact congrArg (fun v : V j => e ⟨j, v⟩) (hfix j ⟨x, hx⟩ hb t)

private abbrev P (j : J) := PointedTopCat.pointedPair.obj (Y j)

private def markLeg (j : J) : P Y j ⟶ TopPair.ofSubset (marks Y) :=
  TopPair.ofHom (TopCat.sigmaι (fun i => (Y i).right) j)
    (TopCat.ofHom (ContinuousMap.const _ ⟨⟨j, (Y j).hom PUnit.unit⟩, rfl⟩)) (by ext; rfl)

private def markCofan : Cofan (P Y) := Cofan.mk _ (markLeg Y)

private def markDesc (s : Cofan (P Y)) : TopPair.ofSubset (marks Y) ⟶ s.pt := by
  let f : unionSpace Y ⟶ s.pt.fst := TopCat.ofHom
    ⟨fun x => TopPair.Hom.fst (s.inj x.1) x.2, continuous_sigma fun j =>
      (TopPair.Hom.fst (s.inj j)).hom.continuous⟩
  let g (a : marks Y) : s.pt.snd := TopPair.Hom.snd (s.inj a.val.1) PUnit.unit
  have comm (a : marks Y) : s.pt.map (g a) = f a.val := by
    obtain ⟨⟨j, x⟩, hx⟩ := a
    change x = (Y j).hom PUnit.unit at hx
    subst x
    exact ConcreteCategory.congr_hom (TopPair.Hom.w (s.inj j)) PUnit.unit
  let g' : TopCat.of (marks Y) ⟶ s.pt.snd := TopCat.ofHom ⟨g,
    s.pt.isEmbedding_map.isInducing.continuous_iff.mpr <|
      (show Continuous (fun a : marks Y => f a.val) from
        f.hom.continuous.comp continuous_subtype_val).congr (fun a => (comm a).symm)⟩
  exact TopPair.ofHom f g' (TopCat.ext comm)

private def markIsColimit : IsColimit (markCofan Y) :=
  Cofan.IsColimit.mk _ (markDesc Y) (fun _ _ => by ext <;> rfl) (by
    intro s m hm
    have fst (a : unionSpace Y) : TopPair.Hom.fst m a = TopPair.Hom.fst (markDesc Y s) a := by
      obtain ⟨j, x⟩ := a
      exact ConcreteCategory.congr_hom (congrArg TopPair.Hom.fst (hm j)) x
    apply MorphismProperty.Arrow.Hom.ext
    · apply TopCat.ext
      intro a
      apply s.pt.isEmbedding_map.injective
      exact (ConcreteCategory.congr_hom (TopPair.Hom.w m) a).trans ((fst a.val).trans
        (ConcreteCategory.congr_hom (TopPair.Hom.w (markDesc Y s)) a).symm)
    · exact TopCat.ext fst)

private def markSetoid : Setoid (unionSpace Y) where
  r x y := x = y ∨ x ∈ marks Y ∧ y ∈ marks Y
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (Or.inl ∘ Eq.symm) (Or.inr ∘ And.symm), by
    rintro a b c (rfl | ⟨ha, hb⟩) h
    · exact h
    · rcases h with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩⟩

private abbrev quotientMap : unionSpace Y ⟶ TopCat.of (Quotient (markSetoid Y)) :=
  TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩

private def quotientPointed (k : J) : PointedTopCat.{u} :=
  Under.mk (TopCat.ofHom (ContinuousMap.const PUnit (quotientMap Y ⟨k, (Y k).hom PUnit.unit⟩)))

private def quotientLeg (k j : J) : Y j ⟶ quotientPointed Y k :=
  Under.homMk (TopCat.sigmaι (fun i => (Y i).right) j ≫ quotientMap Y) (by
    apply TopCat.ext
    rintro ⟨⟩
    exact Quotient.sound (Or.inr ⟨rfl, rfl⟩ : (markSetoid Y).r _ _))

private def collapsePairMap (k : J) : TopPair.ofSubset (marks Y) ⟶
    PointedTopCat.pointedPair.obj (quotientPointed Y k) :=
  TopPair.ofHom (quotientMap Y) (TopCat.ofHom (ContinuousMap.const _ PUnit.unit)) (by
    apply TopCat.ext
    intro a
    exact Quotient.sound (Or.inr ⟨rfl, a.property⟩ : (markSetoid Y).r _ _))

private theorem collapse_iso (k : J) (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _))
    (G : AddCommGrpCat.{u}) (n : ℤ) :
    IsIso (((singularHomologyIntData _ G).Hₚ n).map (collapsePairMap Y k)) := by
  have : Nonempty J := ⟨k⟩
  let q := quotientMap Y
  let E := singularHomologyIntData _ G
  let A := marks Y
  let B := q '' A
  let W := quotientPointed Y k
  let p := W.hom PUnit.unit
  have hb : B = {p} := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact Quotient.sound (Or.inr ⟨ha, rfl⟩ : (markSetoid Y).r _ _)
    · rintro rfl
      exact ⟨⟨k, (Y k).hom PUnit.unit⟩, rfl, rfl⟩
  let : Unique B :=
    ⟨⟨⟨p, hb.ge (mem_singleton p)⟩⟩, fun b => Subtype.ext (hb.le b.property)⟩
  let f := TopPair.ofSubsetHom q (mapsTo_image q A)
  let e : TopPair.ofSubset B ≅ PointedTopCat.pointedPair.obj W := MorphismProperty.Arrow.isoMk
    (TopCat.isoOfHomeo (Homeomorph.homeomorphOfUnique B PUnit)) (Iso.refl _) (by
      apply TopCat.ext
      intro a
      exact (show a.val = p from hb.le a.property).symm)
  have he : collapsePairMap Y k = f ≫ e.hom := by ext <;> rfl
  have : IsIso ((E.Hₚ n).map f) := E.isIso_map_collapse_of_isGoodPair n q
    isQuotientMap_quotient_mk' (goodMarks Y hg) (fun _ _ => Quotient.eq)
  change IsIso ((E.Hₚ n).map (collapsePairMap Y k))
  rw [he, Functor.map_comp]
  infer_instance

private def wedgeCofanAux (k : J) (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _))
    (G : AddCommGrpCat.{u}) (n : ℤ) :
    let F := (singularHomologyIntData _ G).reducedH n
    IsColimit (Cofan.mk (F.obj (quotientPointed Y k)) fun j => F.map (quotientLeg Y k j)) := by
  let E := singularHomologyIntData _ G
  let F := E.Hₚ n
  letI := TopPair.HomologyTheoryData.IsAdditive.preservesDiscreteCoproducts (E := E) n J
  let c := markCofan Y
  let hc := (Cofan.isColimitMapCoconeEquiv F (P Y) c) (isColimitOfPreserves F (markIsColimit Y))
  let f := F.map (collapsePairMap Y k)
  haveI : IsIso f := collapse_iso Y k hg G n
  let e := asIso f
  apply IsColimit.ofIsoColimit hc
  refine Cocone.ext e ?_
  rintro ⟨j⟩
  exact (F.map_comp (markLeg Y j) (collapsePairMap Y k)).symm.trans
    (congrArg F.map (show markLeg Y j ≫ collapsePairMap Y k =
      PointedTopCat.pointedPair.map (quotientLeg Y k j) by ext <;> rfl))

private abbrev point : PointedTopCat.{u} := Under.mk (𝟙 (TopCat.of PUnit.{u+1}))

private def augmented : Option J → PointedTopCat.{u}
  | none => point
  | some j => Y j

/-- **The wedge of a family of pointed spaces.** For pointed spaces $(X_j,x_j)$, their wedge
identifies all basepoints in their disjoint union, with the quotient topology. The common
class is its basepoint; for an empty family the pointed wedge is a single point.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Wedge Sum”, p. 10, for the basepoint identification.
The empty family uses the pointed coproduct convention. -/
def pointedWedge : PointedTopCat.{u} := quotientPointed (augmented Y) none

/-- **Inclusion of a summand in a wedge.** For a pointed family $(X_j,x_j)$ and an index $i$,
the canonical based map $X_i\to\bigvee_j X_j$ sends each point to its quotient class.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, “Wedge Sum”, p. 10, and §2.1, Corollary 2.25, p. 126. -/
def pointedWedgeInclusion (i : J) : Y i ⟶ pointedWedge Y := quotientLeg (augmented Y) none (some i)

private theorem augmented_good (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _)) :
    ∀ j, IsGoodPair ({((augmented Y) j).hom PUnit.unit} : Set _) := by
  rintro (_ | j)
  · change IsGoodPair ({PUnit.unit} : Set PUnit.{u+1})
    rw [show ({PUnit.unit} : Set PUnit.{u+1}) = univ by ext ⟨⟩; simp]
    exact ⟨univ_nonempty, isClosed_univ, univ, Filter.univ_mem, ⟨Prod.fst, continuous_fst⟩,
      fun _ => rfl, fun _ => trivial, fun _ _ _ => rfl⟩
  · exact hg j

private def omitInitial {C : Type*} [Category* C] {Z : Option J → C}
    (s : Cofan Z) (hs : IsColimit s) (h0 : IsInitial (Z none)) :
    IsColimit (Cofan.mk s.pt fun j => s.inj (some j)) := by
  let legs (t : Cofan fun j => Z (some j)) : ∀ k : Option J, Z k ⟶ t.pt
    | none => h0.to t.pt
    | some j => t.inj j
  exact Cofan.IsColimit.mk _ (fun t => hs.desc (Cofan.mk t.pt (legs t)))
    (fun t j => hs.fac (Cofan.mk t.pt (legs t)) ⟨some j⟩) (by
      intro t m hm
      apply Cofan.IsColimit.hom_ext hs
      rintro (_ | j)
      · apply h0.hom_ext
      · exact (hm j).trans (hs.fac (Cofan.mk t.pt (legs t)) ⟨some j⟩).symm)

private def pointedDesc (k : J) (s : Cofan Y) : quotientPointed Y k ⟶ s.pt := by
  let f (x : unionSpace Y) := (s.inj x.1).right x.2
  have h : ∀ a b, (markSetoid Y).r a b → f a = f b := by
    rintro a b (rfl | ⟨ha, hb⟩)
    · rfl
    · dsimp only [f]
      rw [show a.2 = (Y a.1).hom PUnit.unit from ha, show b.2 = (Y b.1).hom PUnit.unit from hb,
        PointedTopCat.map_basepoint, PointedTopCat.map_basepoint]
  let g : (quotientPointed Y k).right ⟶ s.pt.right := TopCat.ofHom
    ⟨Quotient.lift f h, continuous_quot_lift h (continuous_sigma fun j => (s.inj j).right.hom.2)⟩
  exact Under.homMk g (TopCat.ext fun _ => PointedTopCat.map_basepoint (s.inj k))

private def quotientPointedIsColimit (k : J) :
    IsColimit (Cofan.mk (quotientPointed Y k) (quotientLeg Y k)) :=
  Cofan.IsColimit.mk _ (pointedDesc Y k) (fun _ _ => by ext; rfl) (by
    intro s m hm
    apply CommaMorphism.ext (by subsingleton)
    apply TopCat.ext
    intro x
    obtain ⟨⟨j, y⟩, rfl⟩ := Quotient.exists_rep x
    exact ConcreteCategory.congr_hom (congrArg Under.Hom.right (hm j)) y)

/-- **Based maps out of a wedge.** Given a pointed space $T$, any family of continuous based
maps $X_j\to T$ extends uniquely to a continuous based map $\bigvee_jX_j\to T$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Chapter 0, p. 10, for the defining quotient topology of the wedge. -/
def pointedWedgeIsCoproduct : IsColimit (Cofan.mk (pointedWedge Y) (pointedWedgeInclusion Y)) :=
  omitInitial _ (quotientPointedIsColimit (augmented Y) none)
    (IsInitial.ofUniqueHom (fun T => Under.homMk T.hom (Category.id_comp _))
      (fun T m => by
        apply CommaMorphism.ext (by subsingleton)
        exact (Category.id_comp m.right).symm.trans m.w))

private def wedgeCofan (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _))
    (G : AddCommGrpCat.{u}) (n : ℤ) :
    let F := (singularHomologyIntData _ G).reducedH n
    IsColimit (Cofan.mk (F.obj (pointedWedge Y)) fun j => F.map (pointedWedgeInclusion Y j)) := by
  let E := singularHomologyIntData _ G
  let F := E.reducedH n
  haveI : IsIso (point.{u}).hom := inferInstanceAs (IsIso (𝟙 (TopCat.of PUnit.{u+1})))
  exact omitInitial (Z := fun i => F.obj (augmented Y i)) _
    (wedgeCofanAux (augmented Y) none (augmented_good Y hg) G n)
    (TopPair.HomologyTheoryData.IsExact.isZero_reducedH_of_isIso_basepoint E n point).isInitial

/-- **The inclusions give the direct sum decomposition of reduced homology of a wedge.**
Let $(X_j,x_j)$ be any family of pointed spaces such that each basepoint is closed and is a
deformation retract of a neighborhood. For any abelian group $G$ and any integer $n$, the
homomorphism $\bigoplus_j\widetilde H_n(X_j;G)\to\widetilde H_n(\bigvee_j X_j;G)$ whose
restriction to each summand is induced by its inclusion into the wedge is an isomorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.25, p. 126 (integral coefficients), and §2.2, p. 153
(extension of the pair and excision results to general coefficients). -/
theorem isIso_reducedSingularHomology_wedge (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _))
    (G : AddCommGrpCat.{u}) (n : ℤ) : IsIso (Sigma.desc fun j =>
      ((singularHomologyIntData _ G).reducedH n).map (pointedWedgeInclusion Y j)) := by
  let F := (singularHomologyIntData _ G).reducedH n
  let c := Cofan.mk (F.obj (pointedWedge Y)) (fun j => F.map (pointedWedgeInclusion Y j))
  let h : IsColimit c := wedgeCofan Y hg G n
  let e := (coproductIsCoproduct (fun j => F.obj (Y j))).coconePointUniqueUpToIso h
  have he : Sigma.desc (fun j => F.map (pointedWedgeInclusion Y j)) = e.hom := by
    apply Sigma.hom_ext
    intro j
    exact (Sigma.ι_comp_desc _ _).trans (colimit.comp_coconePointUniqueUpToIso_hom h ⟨j⟩).symm
  rw [he]
  infer_instance

/-- **The wedge isomorphism on augmented singular homology.** For a family of pointed spaces
whose basepoints are closed deformation retracts of neighborhoods, the inclusions induce an
isomorphism from the direct sum of the reduced singular homology groups with abelian
coefficients $G$ onto the reduced homology of the wedge, including reduced degree zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.25, p. 126 (integral case), and §2.2, p. 153 for coefficients. -/
theorem isIso_reducedSingularHomology_wedge_nat
    (hg : ∀ j, IsGoodPair ({(Y j).hom PUnit.unit} : Set _)) (G : AddCommGrpCat.{u}) (n : ℕ) :
    IsIso (Sigma.desc fun j =>
      (reducedSingularHomologyFunctor _ G n).map (pointedWedgeInclusion Y j).right) := by
  let F := Under.forget (TopCat.of PUnit) ⋙ reducedSingularHomologyFunctor _ G n
  let T := (singularHomologyIntData _ G).reducedH (n : ℤ)
  let e : F ≅ T := reducedSingularHomologyNatToIntIso _ G n
  let m := Sigma.desc fun j => F.map (pointedWedgeInclusion Y j)
  let m' := Sigma.desc fun j => T.map (pointedWedgeInclusion Y j)
  let a := Sigma.mapIso fun j => e.app (Y j)
  have he : m ≫ (e.app (pointedWedge Y)).hom = a.hom ≫ m' := by
    apply Sigma.hom_ext
    intro j
    dsimp only [m, m', a]
    rw [← Category.assoc, Sigma.ι_comp_desc, ← Category.assoc, Sigma.ι_mapIso_hom, Category.assoc,
      Sigma.ι_comp_desc]
    exact e.hom.naturality _
  have : IsIso m' := isIso_reducedSingularHomology_wedge Y hg G n
  have hm : m = (a.hom ≫ m') ≫ (e.app (pointedWedge Y)).inv :=
    (Iso.eq_comp_inv _).mpr he
  change IsIso m
  rw [hm]
  infer_instance

end AlgebraicTopology
