/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.TripleSequenceExact
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Mayer–Vietoris for homology supported on two closed sets

Write $H_i(X\mid K)$ for $H_i(X,X\setminus K)$. Compare the two triples obtained by including
the complements of the supports in their union. Excision identifies the first relative groups
of the two triples, while the ambient space remains fixed.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  proof of Lemma 3.27, step (1), p. 237. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set Topology

universe u

namespace AlgebraicTopology.ClosedSupport

variable {X : TopCat.{u}} (A B : Set X) (G : AddCommGrpCat.{u})

abbrev group (q : ℤ) (K : Set X) :=
  (relativeSingularHomologyIntFunctor _ G q).obj (TopPair.ofSubset (X := X) Kᶜ)

abbrev restrict (q : ℤ) {K L : Set X} (h : K ⊆ L) : group G q L ⟶ group G q K :=
  (relativeSingularHomologyIntFunctor _ G q).map (TopPair.ofHom (𝟙 X)
    (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr h)) rfl)

private abbrev row {K L : Set X} (h : K ⊆ L) : TopTriple.{u} :=
  ⟨ComposableArrows.mk₂ (TopCat.subspaceInclOfSubset h) (TopCat.subspaceIncl L),
    (IsEmbedding.subtypeVal (p := fun x => x ∈ L)).of_comp_iff.mp
      (IsEmbedding.subtypeVal (p := fun x => x ∈ K)), IsEmbedding.subtypeVal⟩

-- The square compares (Aᶜ ∩ Bᶜ ⊆ Aᶜ ⊆ X) to (Bᶜ ⊆ Aᶜ ∪ Bᶜ ⊆ X).
-- Written with complements of unions and intersections, its outer pairs are exactly
-- those defining the four supported homology groups.
private abbrev T := row (compl_subset_compl.mpr (subset_union_left (s := A) (t := B)))
private abbrev S := row (compl_subset_compl.mpr (inter_subset_right (s := A) (t := B)))

private def square : T A B ⟶ S A B :=
  ⟨ComposableArrows.homMk₂ (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr subset_union_right))
    (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr inter_subset_left)) (𝟙 X) rfl rfl⟩

private abbrev H := singularHomologyIntData AddCommGrpCat.{u} G
private abbrev rel (q : ℤ) := relativeSingularHomologyIntFunctor _ G q
private abbrev ex (q : ℤ) := (rel G q).map (topTriplePair01.map (square A B))

private abbrev nestedHomeo {Y : Type*} [TopologicalSpace Y] {D W : Set Y} (h : D ⊆ W) :
    (Subtype.val ⁻¹' D : Set W) ≃ₜ D :=
  IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by simpa only [Subtype.range_coe] using h)

private abbrev W := TopCat.of ↥((A ∩ B)ᶜ : Set X)
private abbrev P : Set (W A B) := Subtype.val ⁻¹' Bᶜ
private abbrev Q : Set (W A B) := Subtype.val ⁻¹' Aᶜ

private def sourceIso : TopPair.excisionSource (W A B) (P A B) (Q A B) ≅
    topTriplePair01.obj (T A B) := by
  have hQ : Aᶜ ⊆ (A ∩ B)ᶜ := compl_subset_compl.mpr inter_subset_left
  have hI : (A ∪ B)ᶜ ⊆ (A ∩ B)ᶜ := (compl_subset_compl.mpr subset_union_left).trans hQ
  have hi : (Subtype.val ⁻¹' (A ∪ B)ᶜ : Set (W A B)) = P A B ∩ Q A B := by
    ext w; simp [P, Q, and_comm]
  let f : TopCat.of ↥(P A B ∩ Q A B) ≅ TopCat.of ↥((A ∪ B)ᶜ) :=
    TopCat.isoOfHomeo ((Homeomorph.setCongr hi.symm).trans (nestedHomeo hI))
  let g : TopCat.of ↥(Q A B) ≅ TopCat.of ↥(Aᶜ) := TopCat.isoOfHomeo (nestedHomeo hQ)
  exact MorphismProperty.Arrow.isoMk f g (by ext; rfl)

private def targetIso : TopPair.excisionTarget (W A B) (P A B) ≅ topTriplePair01.obj (S A B) := by
  let f : TopCat.of ↥(P A B) ≅ TopCat.of ↥(Bᶜ) :=
    TopCat.isoOfHomeo (nestedHomeo (compl_subset_compl.mpr inter_subset_right))
  exact MorphismProperty.Arrow.isoMk f (Iso.refl (W A B)) (by ext; rfl)

private lemma cover (hA : IsClosed A) (hB : IsClosed B) :
    (univ : Set (W A B)) ⊆ interior (P A B) ∪ interior (Q A B) := by
  rw [(hB.isOpen_compl.preimage continuous_subtype_val).interior_eq,
    (hA.isOpen_compl.preimage continuous_subtype_val).interior_eq]
  intro w _
  by_cases hw : w.val ∈ B
  · exact Or.inr (fun ha => w.property ⟨ha, hw⟩)
  · exact Or.inl hw

private lemma excision (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) : IsIso (ex A B G q) := by
  let k := TopPair.excisionHom (W A B) (P A B) (Q A B)
  have : IsIso ((rel G q).map k) :=
    TopPair.HomologyTheoryData.IsExcisive.isIso_map_excision (E := H G) q _ _ _ (cover A B hA hB)
  have fac : (sourceIso A B).hom ≫ topTriplePair01.map (square A B) = k ≫ (targetIso A B).hom := by
    ext <;> rfl
  apply IsIso.of_isIso_fac_left (f := ((rel G q).mapIso (sourceIso A B)).hom)
    (h := (rel G q).map k ≫ ((rel G q).mapIso (targetIso A B)).hom)
  simpa only [Functor.mapIso_hom, ex, Functor.map_comp] using congrArg (rel G q).map fac

private abbrev α (q : ℤ) (D : TopTriple.{u}) := (rel G q).map (topTriplePair01To02.app D)
private abbrev β (q : ℤ) (D : TopTriple.{u}) := (rel G q).map (topTriplePair02To12.app D)
private abbrev δ (q : ℤ) (D : TopTriple.{u}) := ((H G).tripleBoundaryNatTrans q).app D
private abbrev αβ (q : ℤ) (D : TopTriple.{u}) : Function.Exact (α G q D) (β G q D) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence (H G) q D).exact 0)
private abbrev βδ (q : ℤ) (D : TopTriple.{u}) : Function.Exact (β G q D) (δ G q D) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence (H G) q D).exact 1)
private abbrev δα (q : ℤ) (D : TopTriple.{u}) : Function.Exact (δ G q D) (α G (q - 1) D) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    ((TopPair.HomologyTheoryData.IsExact.exact_tripleSequence (H G) q D).exact 2)

private abbrev v₂ (q : ℤ) := (rel G q).map (topTriplePair02.map (square A B))
private abbrev v₃ (q : ℤ) := (rel G q).map (topTriplePair12.map (square A B))

private lemma nat₁ (q : ℤ) (x) :
    v₂ A B G q (α G q (T A B) x) = α G q (S A B) (ex A B G q x) :=
  ConcreteCategory.congr_hom ((ComposableArrows.naturality'
    (((H G).tripleSequenceFunctor q).map (square A B)) 0 1)) x

private lemma nat₂ (q : ℤ) (x) :
    v₃ A B G q (β G q (T A B) x) = β G q (S A B) (v₂ A B G q x) :=
  ConcreteCategory.congr_hom (ComposableArrows.naturality'
    (((H G).tripleSequenceFunctor q).map (square A B)) 1 2) x

private lemma nat₃ (q : ℤ) (x) :
    ex A B G (q - 1) (δ G q (T A B) x) = δ G q (S A B) (v₃ A B G q x) :=
  ConcreteCategory.congr_hom (ComposableArrows.naturality'
    (((H G).tripleSequenceFunctor q).map (square A B)) 2 3) x

private def back (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :=
  @CategoryTheory.inv _ _ _ _ (ex A B G q) (excision A B G hA hB q)

private lemma ex_back (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) (x) :
    ex A B G q (back A B G hA hB q x) = x := by
  have := excision A B G hA hB q
  exact ConcreteCategory.congr_hom (IsIso.inv_hom_id (ex A B G q)) x

private lemma back_ex (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) (x) :
    back A B G hA hB q (ex A B G q x) = x := by
  have := excision A B G hA hB q
  exact ConcreteCategory.congr_hom (IsIso.hom_inv_id (ex A B G q)) x

/-- **Connecting map for two closed supports.** For closed subsets $A,B$ of a space $X$,
write $H_i(X\mid K;G)=H_i(X,X\setminus K;G)$ with abelian coefficients $G$. The support
sequence has a connecting map from $H_i(X\mid A\cap B;G)$ to $H_{i-1}(X\mid A\cup B;G)$.
It is the triple boundary for the nested complements, followed by inverse excision and the
inclusion of the excised pair into the ambient pair.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (1), p. 237, for compact supports in a manifold.
The closed-set form and the displayed choice of connecting map are derived here. -/
def boundary (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    group G q (A ∩ B) ⟶ group G (q - 1) (A ∪ B) :=
  δ G q (S A B) ≫ back A B G hA hB (q - 1) ≫ α G (q - 1) (T A B)

-- With ordinary (unsigned) restrictions to the two pieces, subtract on their overlap.
@[expose] def toPieces (q : ℤ) : group G q (A ∪ B) →+ group G q A × group G q B :=
  (restrict G q (subset_union_left (s := A) (t := B))).hom.prod
    (restrict G q subset_union_right).hom

@[expose] def difference (q : ℤ) : group G q A × group G q B →+ group G q (A ∩ B) :=
  ((restrict G q inter_subset_left).hom.comp (AddMonoidHom.fst _ _)) -
    ((restrict G q inter_subset_right).hom.comp (AddMonoidHom.snd _ _))

private lemma at_pieces (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    Function.Exact (toPieces A B G q) (difference A B G q) := by
  change ∀ p : ((rel G q).obj (topTriplePair12.obj (T A B))) ×
    ((rel G q).obj (topTriplePair02.obj (S A B))), _
  rintro ⟨a, b⟩
  change v₃ A B G q a - β G q (S A B) b = 0 ↔ ∃ x, (β G q (T A B) x, v₂ A B G q x) = (a, b)
  rw [sub_eq_zero]
  constructor
  · intro hab
    have hδ : δ G q (T A B) a = 0 := by
      have := excision A B G hA hB (q - 1)
      apply (ConcreteCategory.bijective_of_isIso (ex A B G (q - 1))).injective
      erw [map_zero, nat₃ A B G q a, hab]
      exact (βδ G q (S A B) _).2 ⟨b, rfl⟩
    obtain ⟨x, hx⟩ := (βδ G q (T A B) a).1 hδ
    have hd : β G q (S A B) (b - v₂ A B G q x) = 0 := by
      rw [map_sub, ← nat₂, hx, hab, sub_self]
    obtain ⟨v, hv⟩ := (αβ G q (S A B) _).1 hd
    let u := back A B G hA hB q v
    refine ⟨x + α G q (T A B) u, Prod.ext ?_ ?_⟩
    · change β G q (T A B) _ = a
      rw [map_add, hx, (αβ G q (T A B) _).2 ⟨u, rfl⟩, add_zero]
    · change v₂ A B G q _ = b
      rw [map_add, nat₁, show ex A B G q u = v from ex_back .., hv, add_sub_cancel]
  · rintro ⟨x, h⟩
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact (congrArg (v₃ A B G q) h₁.symm).trans ((nat₂ A B G q x).trans (congrArg _ h₂))

private lemma at_overlap (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    Function.Exact (difference A B G q) (boundary A B G hA hB q) := by
  change ∀ z : ((rel G q).obj (topTriplePair12.obj (S A B))), _
  intro z
  let d := back A B G hA hB (q - 1)
  change α G (q - 1) (T A B) (d (δ G q (S A B) z)) = 0 ↔ _
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := (δα G q (T A B) _).1 hz
    have he := congrArg (ex A B G (q - 1)) ha
    change ex A B G (q - 1) (δ G q (T A B) a) =
      ex A B G (q - 1) (back A B G hA hB (q - 1) (δ G q (S A B) z)) at he
    rw [nat₃, ex_back] at he
    have hd : δ G q (S A B) (z - v₃ A B G q a) = 0 := by rw [map_sub, he, sub_self]
    obtain ⟨b, hb⟩ := (βδ G q (S A B) _).1 hd
    refine ⟨(a, -b), ?_⟩
    change v₃ A B G q a - β G q (S A B) (-b) = z
    rw [map_neg, sub_neg_eq_add, hb, add_sub_cancel]
  · rintro ⟨⟨a, b⟩, rfl⟩
    change α G (q - 1) (T A B) (d (δ G q (S A B) (v₃ A B G q a - β G q (S A B) b))) = 0
    erw [map_sub, ← nat₃ A B G q a, (βδ G q (S A B) _).2 ⟨b, rfl⟩, sub_zero]
    exact (congrArg (α G (q - 1) (T A B)) (back_ex A B G hA hB _ _)).trans
      ((δα G q (T A B) _).2 ⟨a, rfl⟩)

private lemma at_union (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    Function.Exact (boundary A B G hA hB q) (toPieces A B G (q - 1)) := by
  intro x
  let k := q - 1
  change (β G k (T A B) x, v₂ A B G k x) = (0, 0) ↔ _
  constructor
  · intro h
    obtain ⟨u, hu⟩ := (αβ G k (T A B) x).1 (congrArg Prod.fst h)
    have hd : α G k (S A B) (ex A B G k u) = 0 :=
      (nat₁ A B G k u).symm.trans ((congrArg (v₂ A B G k) hu).trans (congrArg Prod.snd h))
    obtain ⟨z, hz⟩ := (δα G q (S A B) _).1 hd
    refine ⟨z, ?_⟩
    change α G k (T A B) (back A B G hA hB k (δ G q (S A B) z)) = x
    rw [hz, back_ex, hu]
  · rintro ⟨z, rfl⟩
    let u := back A B G hA hB k (δ G q (S A B) z)
    refine Prod.ext ((αβ G k (T A B) _).2 ⟨u, rfl⟩) ?_
    change v₂ A B G k (α G k (T A B) u) = 0
    rw [nat₁, show ex A B G k u = δ G q (S A B) z from ex_back ..]
    exact (δα G q (S A B) _).2 ⟨z, rfl⟩

/-- **Mayer–Vietoris sequence for two closed supports.** Let $A,B$ be closed in $X$ and $G$
be an abelian group. In every integer degree $q$, the sequence of relative singular groups
$H_q(X\mid A\cup B)\to H_q(X\mid A)\oplus H_q(X\mid B)\to H_q(X\mid A\cap B)
\to H_{q-1}(X\mid A\cup B)\to H_{q-1}(X\mid A)\oplus H_{q-1}(X\mid B)$ is exact at its
three internal terms. Here $H_q(X\mid K)=H_q(X,X\setminus K;G)$. The first arrow takes both
restrictions and the second subtracts the two restrictions to the overlap.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (1), p. 237, for compact subsets in a manifold.
Negating the second component gives the restriction-and-difference convention used here. -/
theorem exact_sequence (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    Function.Exact (toPieces A B G q) (difference A B G q) ∧
    Function.Exact (difference A B G q) (boundary A B G hA hB q) ∧
    Function.Exact (boundary A B G hA hB q) (toPieces A B G (q - 1)) :=
  ⟨at_pieces A B G hA hB q, at_overlap A B G hA hB q, at_union A B G hA hB q⟩

private lemma pieces_injective (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    [Subsingleton (group G (q + 1) (A ∩ B))] : Function.Injective (toPieces A B G q) := by
  have aux (j k : ℤ) (hj : j - 1 = k) [Subsingleton (group G j (A ∩ B))] :
      Function.Injective (toPieces A B G k) := by
    subst k
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨z, hz⟩ := (at_union A B G hA hB j c).mp hc
    rw [Subsingleton.elim z 0, map_zero] at hz
    exact hz.symm
  exact aux (q + 1) q (by omega)

/-- **Gluing two supported classes.** Let $A,B$ be closed in $X$ and suppose
$H_{q+1}(X\mid A\cap B;G)=0$. Given classes on $A$ and $B$ in degree $q$ with abelian
coefficients $G$, there is a unique class on $A\cup B$ restricting to both if and only if
the two restrictions to $A\cap B$ agree. The groups here are the relative singular groups
for the complements of the indicated supports.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (1), p. 237. The gluing criterion is stated
here for any two closed supports satisfying the indicated vanishing. -/
theorem existsUnique_glue_iff (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    [Subsingleton (group G (q + 1) (A ∩ B))] (a : group G q A) (b : group G q B) :
    (∃! c : group G q (A ∪ B), toPieces A B G q c = (a, b)) ↔
      restrict G q inter_subset_left a = restrict G q inter_subset_right b := by
  have he := at_pieces A B G hA hB q (a, b)
  change restrict G q inter_subset_left a - restrict G q inter_subset_right b = 0 ↔ _ at he
  rw [sub_eq_zero] at he
  exact ⟨fun h => he.mpr h.exists, fun h => by
    obtain ⟨c, hc⟩ := he.mp h
    exact ⟨c, hc, fun d hd => pieces_injective A B G hA hB q (hd.trans hc.symm)⟩⟩

lemma vanishing_union (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    [Subsingleton (group G (q + 1) (A ∩ B))] [Subsingleton (group G q A)]
    [Subsingleton (group G q B)] : Subsingleton (group G q (A ∪ B)) :=
  (pieces_injective A B G hA hB q).subsingleton

abbrev Represents (q : ℤ) (s : (x : X) → group G q {x}) (K : Set X) (c : group G q K) :=
  ∀ (x : X) (hx : x ∈ K), restrict G q (singleton_subset_iff.mpr hx) c = s x

private lemma restrict_apply {J K L : Set X} (h : J ⊆ K) (k : K ⊆ L) (q : ℤ) (c : group G q L) :
    restrict G q h (restrict G q k c) = restrict G q (h.trans k) c := by
  let f : TopPair.ofSubset (X := X) Lᶜ ⟶ TopPair.ofSubset (X := X) Kᶜ :=
    TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr k)) rfl
  let g : TopPair.ofSubset (X := X) Kᶜ ⟶ TopPair.ofSubset (X := X) Jᶜ :=
    TopPair.ofHom (𝟙 X) (TopCat.subspaceInclOfSubset (compl_subset_compl.mpr h)) rfl
  exact ConcreteCategory.congr_hom ((rel G q).map_comp f g).symm c

/-- **Pasting prescribed point classes across a closed union.** Let $s_x$ be a prescribed
class in $H_q(X,X\setminus\{x\};G)$ for each $x\in X$. Suppose that on each of the closed
sets $A,B$ and on their intersection there is a unique class restricting to the prescribed
point values there. If the degree-$(q+1)$ group supported on $A\cap B$ vanishes, there is a
unique class supported on $A\cup B$ with those point values. No manifold structure is needed
for this implication.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, proof of Lemma 3.27, step (1), p. 237, applied there to a section. -/
theorem paste_point_classes (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    [Subsingleton (group G (q + 1) (A ∩ B))] (s : (x : X) → group G q {x})
    (ha : ∃! c, Represents G q s A c) (hb : ∃! c, Represents G q s B c)
    (hi : ∃! c, Represents G q s (A ∩ B) c) : ∃! c, Represents G q s (A ∪ B) c := by
  have down {K L : Set X} (k : K ⊆ L) {c : group G q L} (hc : Represents G q s L c) :
      Represents G q s K (restrict G q k c) := fun x hx =>
    (restrict_apply G _ k q c).trans (hc x (k hx))
  obtain ⟨a, h₁, e₁⟩ := ha
  obtain ⟨b, h₂, e₂⟩ := hb
  obtain ⟨c, hc, uniq⟩ := (existsUnique_glue_iff A B G hA hB q a b).mpr
    (hi.unique (down inter_subset_left h₁) (down inter_subset_right h₂))
  have la : restrict G q (subset_union_left (t := B)) c = a := congrArg Prod.fst hc
  have lb : restrict G q (subset_union_right (s := A)) c = b := congrArg Prod.snd hc
  refine ⟨c, ?_, fun d hd => uniq d (Prod.ext (e₁ _ (down subset_union_left hd))
    (e₂ _ (down subset_union_right hd)))⟩
  intro x hx
  rcases hx with hx | hx
  · exact (restrict_apply G (singleton_subset_iff.mpr hx) subset_union_left q c).symm.trans
      (la ▸ h₁ x hx)
  · exact (restrict_apply G (singleton_subset_iff.mpr hx) subset_union_right q c).symm.trans
      (lb ▸ h₂ x hx)

end AlgebraicTopology.ClosedSupport
