/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FiniteSpace.MatrixPresentation
public import Mathlib.Topology.Category.FinTopCat
import Mathlib.Data.Fintype.EquivFin

/-!
# Classifying finite spaces by signed incidence matrices

## References

* J. P. May,
  [*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
  §2, Theorem 2.12, p. 5.
-/

public noncomputable section

open Set Function Relation

namespace Topology.FiniteIncidence

variable {ι κ X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {M : Matrix ι ι ℤ} {N : Matrix κ κ ℤ}

namespace Presentation

private lemma sameLabel (P : Presentation X M) (x y : X) :
    P.label x = P.label y ↔ Inseparable x y := by
  let := P.valid.order
  rw [inseparable_iff_specializes_and, P.compares, P.compares,
    ← P.valid.le_iff, ← P.valid.le_iff, le_antisymm_iff]

private def onLabels (P : Presentation X M) (Q : Presentation Y N) (f : X ≃ₜ Y) (i : ι) : κ :=
  Q.label (f (surjInv P.onto i))

private lemma onLabels_label (P : Presentation X M) (Q : Presentation Y N) (f : X ≃ₜ Y) (x : X) :
    onLabels P Q f (P.label x) = Q.label (f x) :=
  (Q.sameLabel ..).mpr (((P.sameLabel ..).mp (rightInverse_surjInv P.onto _)).map f.continuous)

private def labelEquiv (P : Presentation X M) (Q : Presentation Y N) (f : X ≃ₜ Y) : ι ≃ κ where
  toFun := onLabels P Q f
  invFun := onLabels Q P f.symm
  left_inv i := by
    obtain ⟨x, rfl⟩ := P.onto i; rw [onLabels_label, onLabels_label, f.symm_apply_apply]
  right_inv j := by
    obtain ⟨y, rfl⟩ := Q.onto j; rw [onLabels_label, onLabels_label, f.apply_symm_apply]

/-- **A homeomorphism simultaneously relabels the rows and columns.**
A homeomorphism between two presented finite spaces induces a bijection of their labels
which preserves every signed entry and takes the label of each point to the label of
its image. Both cover orientation and diagonal multiplicity are preserved.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12 and proof, p. 5, for finite spaces. The compatibility for a specified
homeomorphism is recorded here. -/
theorem relabel_of_homeomorph (P : Presentation X M) (Q : Presentation Y N) (f : X ≃ₜ Y) :
    ∃ e : ι ≃ κ, (∀ x, e (P.label x) = Q.label (f x)) ∧ ∀ i j, M i j = N (e i) (e j) := by
  let e := labelEquiv P Q f
  have hf (x : X) : e (P.label x) = Q.label (f x) := onLabels_label ..
  refine ⟨e, hf, P.valid.entries_eq Q.valid e ?_ ?_⟩
  · intro i; rw [P.weight, Q.weight]
    exact_mod_cast Nat.card_congr (f.toEquiv.subtypeEquiv (fun x => by
      change P.label x = i ↔ Q.label (f x) = e i; rw [← hf, e.injective.eq_iff]))
  · let := P.valid.order
    let := Q.valid.order
    have key {i j : ι} : e i ≤ e j ↔ i ≤ j := by
      obtain ⟨x, rfl⟩ := P.onto i; obtain ⟨y, rfl⟩ := P.onto j
      rw [hf, hf, Q.valid.le_iff, P.valid.le_iff, ← Q.compares, ← P.compares]
      exact f.isInducing.specializes_iff
    let g : ι ≃o κ := ⟨e, key⟩
    intro i j; rw [← P.valid.covBy_iff, ← Q.valid.covBy_iff]; exact (apply_covBy_apply_iff g).symm

private lemma reach_relabel (e : ι ≃ κ) (he : ∀ i j, M i j = N (e i) (e j)) (i j : ι) :
    ReflTransGen (Edge M) i j ↔ ReflTransGen (Edge N) (e i) (e j) := by
  have fwd (a b : ι) : Edge M a b ↔ Edge N (e a) (e b) := by simp [Edge, he]
  refine ⟨ReflTransGen.lift e (fun _ _ h => (fwd ..).mp h) _ _, fun h => ?_⟩
  have bwd (a b : κ) : Edge N a b → Edge M (e.symm a) (e.symm b) := by
    simpa only [fwd, e.apply_symm_apply] using (id : Edge N a b → Edge N a b)
  simpa only [Function.onFun, e.symm_apply_apply] using ReflTransGen.lift e.symm bwd _ _ h

/-- **Lifting a matrix relabeling to a homeomorphism of the presented spaces.**
Suppose a bijection of labels preserves both indices of every matrix entry. For finite
presented spaces it lifts to a homeomorphism sending each point to the corresponding
label fiber. The lift may permute indistinguishable copies within a fiber.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, proof of Theorem 2.12, p. 5. -/
theorem homeomorph_of_relabel [Finite X] [Finite Y] (P : Presentation X M) (Q : Presentation Y N)
    (e : ι ≃ κ) (he : ∀ i j, M i j = N (e i) (e j)) :
    ∃ f : X ≃ₜ Y, ∀ x, Q.label (f x) = e (P.label x) := by
  classical
  let := Fintype.ofFinite X; let := Fintype.ofFinite Y
  have card (i : ι) : Fintype.card {x // P.label x = i} = Fintype.card {y // Q.label y = e i} := by
    have h := he i i
    rw [P.weight, Q.weight, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact_mod_cast h
  let d (i : ι) := Fintype.equivOfCardEq (card i)
  let f := (Equiv.sigmaFiberEquiv P.label).symm.trans
    ((Equiv.sigmaCongr e d).trans (Equiv.sigmaFiberEquiv Q.label))
  have over (x : X) : Q.label (f x) = e (P.label x) := (d _ ⟨x, rfl⟩).property
  have spec (x y : X) : x ⤳ y ↔ f x ⤳ f y := by
    rw [P.compares, Q.compares, over, over]; exact reach_relabel e he _ _
  refine ⟨⟨f, continuous_def.mpr (fun U hU => isOpen_iff_forall_specializes.mpr
    (fun x y h hy => ((spec x y).mp h).mem_open hU hy)), ?_⟩, over⟩
  apply continuous_def.mpr; intro U hU; apply isOpen_iff_forall_specializes.mpr; intro a b h hb
  exact ((spec (f.symm a) (f.symm b)).mpr (by simpa using h)).mem_open hU hb

/-- **Signed incidence matrices classify finite spaces up to homeomorphism.**
Two finite spaces are homeomorphic exactly when their presentation matrices agree after
one bijection simultaneously relabels the two indices. In particular this applies to
the matrices indexed by the distinct minimal neighborhoods of the spaces.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12, p. 5. Simultaneous index relabeling expresses conjugation by a
permutation matrix without fixing numberings. -/
theorem homeomorphic_iff_relabel [Finite X] [Finite Y] (P : Presentation X M)
    (Q : Presentation Y N) : Nonempty (X ≃ₜ Y) ↔ ∃ e : ι ≃ κ, ∀ i j, M i j = N (e i) (e j) := by
  constructor
  · rintro ⟨f⟩; obtain ⟨e, _, he⟩ := relabel_of_homeomorph P Q f; exact ⟨e, he⟩
  · rintro ⟨e, he⟩; obtain ⟨f, _⟩ := homeomorph_of_relabel P Q e he; exact ⟨f⟩

/-- **Matrix size counts distinct minimal neighborhoods, not all points.**
In a presentation of a finite space, the number of labels is the number of distinct
minimal open neighborhoods. Multiple points with the same neighborhood count only once.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12, p. 5. -/
theorem size_eq_basis [Finite X] (P : Presentation X M) :
    Nat.card ι = Nat.card (range (fun x : X => nhdsKer {x})) := by
  obtain ⟨e, _, _⟩ := P.relabel_of_homeomorph (canonical X) (Homeomorph.refl X)
  exact Nat.card_congr e

end Presentation

universe u

/-- **Finite signed incidence data with no chosen numbering.**
A finite label set together with an admissible integer matrix specifies the data to be
classified up to simultaneous relabeling.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Definition 2.11 and Theorem 2.12, pp. 4–5. Finite sets of labels replace chosen
numberings of the rows and columns. -/
structure Datum where
  Index : Type u
  [finite : Finite Index]
  matrix : Matrix Index Index ℤ
  valid : Admissible matrix

attribute [instance] Datum.finite

-- Relations are equivalences already; the quotients do not select an enumeration.
abbrev SpaceClass := Quot (fun X Y : FinTopCat.{u} => Nonempty (X ≃ₜ Y))

abbrev MatrixClass := Quot (fun A B : Datum.{u} => ∃ e : A.Index ≃ B.Index,
  ∀ i j, A.matrix i j = B.matrix (e i) (e j))

-- Package the canonical matrix and its admissibility proof.
def encode (X : FinTopCat.{u}) : Datum.{u} :=
  ⟨_, incidence X, (canonical X).valid⟩

-- Bundle the realization with its induced topology, not the sigma topology.
def decode (A : Datum.{u}) : FinTopCat.{u} := by
  letI := A.valid.topology
  letI := Fintype.ofFinite (Realization A.matrix)
  exact FinTopCat.of (Realization A.matrix)

private def enc (X : FinTopCat.{u}) : Presentation X (encode X).matrix := canonical X
private def dec (A : Datum.{u}) : Presentation (decode A) A.matrix := A.valid.realize

/-- **Homeomorphism classes of finite spaces correspond to signed matrices up to relabeling.**
Sending a finite topological space to the signed cover matrix of its minimal neighborhoods
induces a bijection of homeomorphism classes with admissible matrices modulo simultaneous
permutation of rows and columns. Its inverse realizes a matrix by making the diagonal
number of copies of each vertex. The empty space corresponds to the empty matrix.

Source: J. P. May,
[*Finite Topological Spaces*](https://www.math.uchicago.edu/~may/MISC/FiniteSpaces.pdf),
§2, Theorem 2.12, p. 5. -/
def classEquiv : SpaceClass.{u} ≃ MatrixClass.{u} where
  toFun := Quot.map encode (fun X Y h => ((enc X).homeomorphic_iff_relabel (enc Y)).mp h)
  invFun := Quot.map decode (fun A B h => ((dec A).homeomorphic_iff_relabel (dec B)).mpr h)
  left_inv := by
    refine Quot.ind (fun X => Quot.sound ?_)
    exact ((dec (encode X)).homeomorphic_iff_relabel (enc X)).mpr ⟨Equiv.refl _, fun _ _ => rfl⟩
  right_inv := by
    refine Quot.ind (fun A => Quot.sound ?_)
    exact ((enc (decode A)).homeomorphic_iff_relabel (dec A)).mp ⟨Homeomorph.refl _⟩

lemma classEquiv_apply (X : FinTopCat.{u}) : classEquiv (Quot.mk _ X) = Quot.mk _ (encode X) :=
  by rfl

lemma classEquiv_symm_apply (A : Datum.{u}) :
    classEquiv.symm (Quot.mk _ A) = Quot.mk _ (decode A) := by rfl

end Topology.FiniteIncidence
