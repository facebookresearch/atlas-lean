/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.TripleSequenceExact
public import MathlibExt.AlgebraicTopology.SingularHomology.SupportRestriction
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
  proof of Lemma 3.27, step (1), p. 237; §2.2, p. 152 (not read; unverified), relative
  Mayer–Vietoris sequence. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Limits Set Topology

universe u

namespace AlgebraicTopology.ClosedSupport

variable {X : TopCat.{u}} (A B : Set X) (G : AddCommGrpCat.{u})

abbrev group (q : ℤ) (K : Set X) :=
  (relativeSingularHomologyIntFunctor _ G q).obj (TopPair.ofSubset (X := X) Kᶜ)

abbrev restrict (q : ℤ) {K L : Set X} (h : K ⊆ L) : group G q L ⟶ group G q K :=
  (relativeSingularHomologyIntFunctor _ G q).map (SupportRestriction.pair h)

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
online edition, §2.2, p. 152 (not read; unverified), relative Mayer–Vietoris sequence, taking
the whole space for both pieces and the complements of $A$ and $B$ as subspaces; used in §3.3,
proof of Lemma 3.27, step (1), p. 237. The connecting map has the form of the one in §2.2,
Exercise 38, p. 159, for the long exact sequences of the triples
$(X,X\setminus(A\cap B),X\setminus B)$ and $(X,X\setminus A,X\setminus(A\cup B))$, whose terms
$H_i(X\setminus A,X\setminus(A\cup B))$ and $H_i(X\setminus(A\cap B),X\setminus B)$ are
identified by excision; Exercise 39 derives relative Mayer–Vietoris sequences this way for CW
pairs whose two pieces coincide. -/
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

-- The supported sequence is the diagonal of the two complement-triple rows and a split row.
private abbrev ofExact {U V W : AddCommGrpCat.{u}} (f : U ⟶ V) (g : V ⟶ W)
    (e : Function.Exact f g) : f ≫ g = 0 := by
  apply ConcreteCategory.ext_apply; intro x; exact e.apply_apply_eq_zero x

private abbrev pairO (j : ℤ) := AddCommGrpCat.of (group G j A × group G j B)
private abbrev pr₁ (j : ℤ) : pairO A B G j ⟶ group G j A :=
  AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
private abbrev inc₂ (j : ℤ) : group G j B ⟶ pairO A B G j :=
  AddCommGrpCat.ofHom ((0 : group G j B →+ group G j A).prod (AddMonoidHom.id _))

private lemma split1 (j : ℤ) : Function.Exact (inc₂ A B G j) (pr₁ A B G j) := by
  rintro ⟨a, b⟩; change a = 0 ↔ ∃ x, ((0 : group G j A), x) = (a, b)
  constructor
  · rintro rfl; exact ⟨_, rfl⟩
  · rintro ⟨x, h⟩; exact (congrArg Prod.fst h).symm

private lemma braidSeq (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    (ComposableArrows.mk₄ (AddCommGrpCat.ofHom (toPieces A B G q))
      (AddCommGrpCat.ofHom (difference A B G q)) (boundary A B G hA hB q)
      (AddCommGrpCat.ofHom (toPieces A B G (q - 1)))).Exact := by
  let t := T A B
  let s := S A B
  let j := q - 1
  let aX := ex A B G q ≫ α G q s
  let aX' := ex A B G j ≫ α G j s
  let rA := δ G q s ≫ back A B G hA hB j
  have ea (k : ℤ) : Function.Exact (ex A B G k ≫ α G k s) (-β G k s) := by
    intro x; change -(β G k s x) = 0 ↔ ∃ y, α G k s (ex A B G k y) = x
    rw [neg_eq_zero, αβ G k s x]; constructor
    · rintro ⟨y, rfl⟩; exact ⟨back A B G hA hB k y, congrArg _ (ex_back ..)⟩
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
  have eb : Function.Exact (-β G q s) rA := by
    intro x; change back A B G hA hB j (δ G q s x) = 0 ↔ ∃ y, -(β G q s y) = x
    constructor
    · intro h
      have hz := (ex_back A B G hA hB j (δ G q s x)).symm.trans
        ((congrArg (ex A B G j) h).trans (map_zero _))
      obtain ⟨y, hy⟩ := (βδ G q s x).1 hz
      exact ⟨-y, by rw [map_neg, neg_neg, hy]⟩
    · rintro ⟨y, rfl⟩; rw [map_neg, (βδ G q s _).2 ⟨y, rfl⟩, neg_zero, map_zero]
  have ec : Function.Exact rA aX' := by
    intro x; change α G j s (ex A B G j x) = 0 ↔ ∃ y, back A B G hA hB j (δ G q s y) = x
    rw [δα G q s]; constructor
    · rintro ⟨y, hy⟩; exact ⟨y, (congrArg (back A B G hA hB j) hy).trans (back_ex ..)⟩
    · rintro ⟨y, rfl⟩; exact ⟨y, (ex_back ..).symm⟩
  let bX : group G q A ⟶ group G j B := 0
  have e1 : Function.Exact (pr₁ A B G q) bX := by
    intro x
    exact ⟨fun _ => ⟨(x, 0), rfl⟩, fun _ => rfl⟩
  have e2 : Function.Exact bX (inc₂ A B G j) := by
    intro x; constructor
    · intro hx; exact ⟨0, (congrArg Prod.snd hx).symm⟩
    · rintro ⟨y, rfl⟩; exact map_zero _
  let br : ExactBraid AddCommGrpCat.{u} := {
    A := _
    X := _
    P := _
    Q := pairO A B G q
    R := _
    B₁ := _
    A₁ := _
    X₁ := _
    P₁ := _
    Q₁ := pairO A B G j
    B₂ := _
    ax := aX, aP := α G q t, pB := β G q t, bA := δ G q t, aP₁ := α G j t, pB₂ := β G j t
    xQ := inc₂ A B G q, qB := pr₁ A B G q, bX := bX, xQ₁ := inc₂ A B G j, qB₂ := pr₁ A B G j
    xR := -β G q s
    rA := rA
    aX := aX'
    pQ := AddCommGrpCat.ofHom (toPieces A B G q)
    qR := AddCommGrpCat.ofHom (difference A B G q)
    pQ₁ := AddCommGrpCat.ofHom (toPieces A B G j)
    z_pB_bA := ofExact _ _ (βδ G q t)
    z_xQ_qB := ofExact _ _ (split1 A B G q)
    z_ax_xR := ofExact _ _ (ea q)
    z_bA_aP₁ := ofExact _ _ (δα G q t)
    z_qB_bX := ofExact _ _ e1
    z_xR_rA := ofExact _ _ eb
    z_rA_aX := ofExact _ _ ec
    z_aP₁_pB₂ := ofExact _ _ (αβ G j t)
    z_bX_xQ₁ := ofExact _ _ e2
    hABB := (ShortComplex.ab_exact_iff_function_exact _).2 (βδ G q t)
    hXBQ := (ShortComplex.ab_exact_iff_function_exact _).2 (split1 A B G q)
    hXA₀ := (ShortComplex.ab_exact_iff_function_exact _).2 (ea q)
    hABA := (ShortComplex.ab_exact_iff_function_exact _).2 (δα G q t)
    hXBB := (ShortComplex.ab_exact_iff_function_exact _).2 e1
    hXAR := (ShortComplex.ab_exact_iff_function_exact _).2 eb
    hXAA := (ShortComplex.ab_exact_iff_function_exact _).2 ec
    hABP₁ := (ShortComplex.ab_exact_iff_function_exact _).2 (αβ G j t)
    hXBX := (ShortComplex.ab_exact_iff_function_exact _).2 e2
    comm_aP := by
      apply ConcreteCategory.ext_apply
      intro x
      exact Prod.ext ((αβ G q t _).2 ⟨x, rfl⟩) (nat₁ A B G q x)
    comm_pB := by rfl
    comm_xR := by
      apply ConcreteCategory.ext_apply
      intro x
      change v₃ A B G q 0 - β G q s x = -(β G q s x)
      rw [map_zero, zero_sub]
    comm_rA := by
      apply ConcreteCategory.ext_apply
      rintro ⟨a, b⟩
      change back A B G hA hB j (δ G q s (v₃ A B G q a - β G q s b)) = δ G q t a
      rw [map_sub, (βδ G q s _).2 ⟨b, rfl⟩, sub_zero]
      exact (congrArg (back A B G hA hB j) (nat₃ A B G q a).symm).trans
        (back_ex A B G hA hB j _)
    comm_bX := by
      apply ConcreteCategory.ext_apply
      intro a
      change α G j s (ex A B G j (δ G q t a)) = 0
      rw [nat₃]
      exact (δα G q s _).2 ⟨_, rfl⟩
    comm_aP₁ := by
      apply ConcreteCategory.ext_apply
      intro x
      exact Prod.ext ((αβ G j t _).2 ⟨x, rfl⟩) (nat₁ A B G j x)
    comm_pB₂ := by rfl
    zero_pq := by
      apply ConcreteCategory.ext_apply
      intro x
      exact sub_eq_zero.mpr (nat₂ A B G q x) }
  exact br.exact

/-- **Mayer–Vietoris sequence for two closed supports.** Let $A,B$ be closed in $X$ and $G$
be an abelian group. In every integer degree $q$, the sequence of relative singular groups
$H_q(X\mid A\cup B)\to H_q(X\mid A)\oplus H_q(X\mid B)\to H_q(X\mid A\cap B)
\to H_{q-1}(X\mid A\cup B)\to H_{q-1}(X\mid A)\oplus H_{q-1}(X\mid B)$ is exact at its
three internal terms. Here $H_q(X\mid K)=H_q(X,X\setminus K;G)$. The first arrow takes both
restrictions and the second subtracts the two restrictions to the overlap.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, p. 152 (not read; unverified), relative Mayer–Vietoris sequence, taking
the whole space for both pieces and the complements of $A$ and $B$ as subspaces; used in §3.3,
proof of Lemma 3.27, step (1), p. 237. Negating the second component gives the
restriction-and-difference convention used here. -/
theorem exact_sequence (hA : IsClosed A) (hB : IsClosed B) (q : ℤ) :
    Function.Exact (toPieces A B G q) (difference A B G q) ∧
    Function.Exact (difference A B G q) (boundary A B G hA hB q) ∧
    Function.Exact (boundary A B G hA hB q) (toPieces A B G (q - 1)) := by
  have h := braidSeq A B G hA hB q
  exact ⟨(ShortComplex.ab_exact_iff_function_exact _).1 (h.exact 0),
    (ShortComplex.ab_exact_iff_function_exact _).1 (h.exact 1),
    (ShortComplex.ab_exact_iff_function_exact _).1 (h.exact 2)⟩

private lemma pieces_injective (hA : IsClosed A) (hB : IsClosed B) (q : ℤ)
    [Subsingleton (group G (q + 1) (A ∩ B))] : Function.Injective (toPieces A B G q) := by
  have aux (j k : ℤ) (hj : j - 1 = k) [Subsingleton (group G j (A ∩ B))] :
      Function.Injective (toPieces A B G k) := by
    subst k
    apply (injective_iff_map_eq_zero _).mpr
    intro c hc
    obtain ⟨z, hz⟩ := ((exact_sequence A B G hA hB j).2.2 c).mp hc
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
  have he := (exact_sequence A B G hA hB q).1 (a, b)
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
    restrict G q h (restrict G q k c) = restrict G q (h.trans k) c :=
  SupportRestriction.map_comp_apply (rel G q) h k c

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
