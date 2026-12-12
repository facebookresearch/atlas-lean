/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-! # Zero rectangles and the size of a bipartite matching -/

@[expose] public section

open Finset

namespace MathlibExt.Combinatorics.ZeroRectangle

variable {R C : Type*}

/-- **Matching a specified set of rows.**
For a Boolean bipartite adjacency matrix, true entries are edges and false entries are zeros.
A finite row set $S$ is matchable if its rows can be sent injectively to columns along edges.
The matching need not cover rows outside $S$ or columns outside its image.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§3.2, Theorem 3.2.2, p. 60, uses distinct representatives for a bipartite matching. The encoding
by an embedding on the row subtype is used here for partial as well as full matchings. -/
def Matchable (M : Matrix R C Bool) (S : Finset R) : Prop :=
  ∃ f : S ↪ C, ∀ i : S, M i (f i) = true

/-- **An all-zero row-column rectangle.**
For finite sets $I$ of rows and $J$ of columns in a Boolean adjacency matrix, the rectangle
$I\times J$ is zero if none of its pairs is an edge. Either side may be empty, in which case
the condition holds regardless of the other side.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for row and column sets with no crossing edge in a square matrix.
The rectangular Boolean predicate, including empty sides, is defined here. -/
def IsZero (M : Matrix R C Bool) (I : Finset R) (J : Finset C) : Prop :=
  ∀ i ∈ I, ∀ j ∈ J, M i j = false

variable [Fintype R] [Fintype C]

-- The matched rows of I have distinct neighbors outside J; the rest are unmatched rows.
private theorem rectangle_bound {M : Matrix R C Bool} {S I : Finset R} {J : Finset C}
    (matched : Matchable M S) (zero : IsZero M I J) :
    I.card + J.card + S.card ≤ Fintype.card R + Fintype.card C := by
  classical
  obtain ⟨f, hf⟩ := matched
  let g (i : ↥(I ∩ S)) : ↥(Jᶜ) :=
    ⟨f ⟨i, (mem_inter.mp i.property).2⟩, mem_compl.mpr fun hj => by
      have edge := hf ⟨i, (mem_inter.mp i.property).2⟩
      rw [zero i (mem_inter.mp i.property).1 _ hj] at edge
      contradiction⟩
  have inj : Function.Injective g := by
    intro i k e
    exact Subtype.ext (congrArg (fun j : S => (j : R)) (f.injective (congrArg Subtype.val e)))
  have bound := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_coe, card_compl] at bound
  have sub : I \ S ⊆ Sᶜ := fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2
  have miss := card_le_card sub
  rw [card_compl] at miss
  have split := card_sdiff_add_card_inter I S
  have := S.card_le_univ; have := J.card_le_univ
  omega

/-- **Zero-rectangle criterion for a prescribed matching deficiency.**
Let a Boolean matrix have $r$ rows and $c$ columns, both finite, and fix a nonnegative integer
$d$. A matching leaves at most $d$ rows unmatched if and only if every all-zero rectangle
with row set $I$ and column set $J$ satisfies $|I|+|J|\le c+d$. Matching means choosing
one true entry in each matched row, with distinct columns. No assumption $r=c$ is needed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for a witness to failure of perfect matching in the square case.
The equivalence for rectangular matrices and arbitrary allowed row deficiency is derived here
using finite Hall matching. -/
theorem matchable_with_deficit_iff (M : Matrix R C Bool) (d : ℕ) :
    (∃ S : Finset R, Matchable M S ∧ Fintype.card R ≤ S.card + d) ↔
      ∀ I J, IsZero M I J → I.card + J.card ≤ Fintype.card C + d := by
  classical
  constructor
  · rintro ⟨S, mat, size⟩ I J z
    have := rectangle_bound mat z
    omega
  · intro bound
    let N (i : R) := Finset.univ.filter fun j : C => M i j = true
    let T (i : R) := (N i).disjSum (Finset.univ : Finset (Fin d))
    have hall (I : Finset R) : I.card ≤ (I.biUnion T).card := by
      by_cases ne : I.Nonempty
      · have z : IsZero M I (I.biUnion N)ᶜ := by
          intro i hi j hj
          cases e : M i j with
          | false => rfl
          | true => exact False.elim ((mem_compl.mp hj) (mem_biUnion.mpr
              ⟨i, hi, mem_filter.mpr ⟨mem_univ _, e⟩⟩))
        have b := bound _ _ z
        rw [card_compl] at b
        have hN := (I.biUnion N).card_le_univ
        have U : I.biUnion T = (I.biUnion N).disjSum (Finset.univ : Finset (Fin d)) := by
          ext x
          cases x with
          | inl j => simp [T]
          | inr j => simpa [T] using (show ∃ a, a ∈ I from ⟨ne.choose, ne.choose_spec⟩)
        rw [U, card_disjSum, card_univ, Fintype.card_fin]; omega
      · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨f, inj, good⟩ := (all_card_le_biUnion_card_iff_exists_injective T).1 hall
    let S := Finset.univ.filter fun i : R => (f i).isLeft
    have left (i : S) := (mem_filter.mp i.property).2
    let g (i : S) := (f i).getLeft (left i)
    have gl (i : S) : Sum.inl (g i) = f i := Sum.inl_getLeft ..
    have right (i : ↥(Sᶜ)) : (f i).isRight := by
      have h := mem_compl.mp i.property
      cases E : f i <;> simp_all [S]
    let extra (i : ↥(Sᶜ)) := (f i).getRight (right i)
    have er (i : ↥(Sᶜ)) : Sum.inr (extra i) = f i := Sum.inr_getRight ..
    have boundExtra := Fintype.card_le_of_injective extra (show Function.Injective extra by
      intro i j e
      exact Subtype.ext (inj ((er i).symm.trans ((congrArg Sum.inr e).trans (er j)))))
    simp only [Fintype.card_coe, card_compl, Fintype.card_fin] at boundExtra
    refine ⟨S, ⟨⟨g, fun i j e => Subtype.ext (inj ((gl i).symm.trans
      ((congrArg Sum.inl e).trans (gl j))))⟩, ?_⟩, by omega⟩
    intro i
    have h := good i
    rw [← gl i] at h
    exact (mem_filter.mp (inl_mem_disjSum.mp h)).2

/-- **A missing perfect matching has an oversized zero rectangle, and conversely.**
In an $n\times n$ Boolean matrix a perfect matching is a permutation selecting a true entry
in every row. No such permutation exists if and only if one can choose rows $I$ and columns
$J$ with $|I|+|J|>n$ and all entries of $I\times J$ false. The threshold concerns the sum
of the two sizes, not the area. The equivalence also covers $n=0$.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for the rectangle when there is no perfect matching. The proof,
converse and explicit empty-matrix case are provided here. -/
theorem no_perfect_iff_zero_rectangle {n : ℕ} (M : Matrix (Fin n) (Fin n) Bool) :
    (¬ ∃ π : Equiv.Perm (Fin n), ∀ i, M i (π i) = true) ↔
      ∃ I J, IsZero M I J ∧ n < I.card + J.card := by
  classical
  have allRows : (∃ S : Finset (Fin n), Matchable M S ∧ n ≤ S.card + 0) ↔
      ∃ π : Equiv.Perm (Fin n), ∀ i, M i (π i) = true := by
    constructor
    · rintro ⟨S, ⟨f, hf⟩, big⟩
      have eq := eq_univ_of_card S (show S.card = Fintype.card (Fin n) by
        have := S.card_le_univ; simp at this ⊢; omega)
      subst S
      let g (i : Fin n) := f ⟨i, mem_univ _⟩
      have inj : Function.Injective g := fun _ _ e => congrArg Subtype.val (f.injective e)
      exact ⟨Equiv.ofBijective g ⟨inj, Finite.surjective_of_injective inj⟩,
        fun i => hf ⟨i, mem_univ _⟩⟩
    · rintro ⟨π, hπ⟩
      refine ⟨univ, ⟨⟨fun i => π i, fun _ _ e => Subtype.ext (π.injective e)⟩, fun i => hπ _⟩, ?_⟩
      simp
  have criterion := matchable_with_deficit_iff M 0
  simp only [Fintype.card_fin, Nat.add_zero] at criterion allRows
  rw [← allRows, criterion]; push Not; rfl

/-- **A maximum matching and a sharp zero-rectangle witness.**
Let $M$ be a finite Boolean bipartite adjacency matrix with $r$ rows and $c$ columns. There
are a matchable row set $S$ of largest size and an all-zero rectangle $I\times J$ of largest
side-size sum. They satisfy $|S|+|I|+|J|=r+c$, with $J$ consisting of precisely those columns
having no neighbor in $I$. Thus the number of rows missed by a maximum matching is exactly
$|I|-|N(I)|$, where $N(I)$ is the set of neighbors of $I$. No square or nonemptiness
assumption is necessary, and empty sides of a zero rectangle are allowed.

Source: Karlin and Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
Exercise 3.3, p. 71, asks for a strict obstruction to perfect matching in a square matrix.
The simultaneous maximum-matching certificate and exact rectangular deficiency formula
are proved here. -/
theorem maximum_matching_witness (M : Matrix R C Bool) :
    ∃ S I : Finset R, ∃ J : Finset C,
      Matchable M S ∧ IsZero M I J ∧ (∀ T, Matchable M T → T.card ≤ S.card) ∧
      (∀ A B, IsZero M A B → A.card + B.card ≤ I.card + J.card) ∧
      (∀ j, j ∈ J ↔ ∀ i ∈ I, M i j = false) ∧
      S.card + I.card + J.card = Fintype.card R + Fintype.card C := by
  classical
  let N (A : Finset R) := Finset.univ.filter (fun j : C => ∃ i ∈ A, M i j = true)
  let score (A : Finset R) := A.card + ((N A)ᶜ).card
  obtain ⟨I, _, best⟩ := Finset.exists_max_image Finset.univ score univ_nonempty
  let J := (N I)ᶜ
  have outside (A : Finset R) (j : C) : j ∈ (N A)ᶜ ↔ ∀ i ∈ A, M i j = false := by simp [N]
  have maximal (A : Finset R) (B : Finset C) (z : IsZero M A B) : A.card + B.card ≤ score I := by
    have sub : B ⊆ (N A)ᶜ := fun j hj => (outside A j).2 (fun i hi => z i hi j hj)
    exact (Nat.add_le_add_left (card_le_card sub) _).trans (best A (mem_univ _))
  have z : IsZero M I J := fun i hi j hj => (outside I j).1 hj i hi
  have c : Fintype.card C ≤ score I := by simpa using maximal ∅ univ (by simp [IsZero])
  let d := score I - Fintype.card C
  obtain ⟨S, mat, size⟩ := (matchable_with_deficit_iff M d).2 (fun A B h =>
    (maximal A B h).trans (by dsimp [d]; omega))
  have cap := rectangle_bound mat z
  have eq : S.card + I.card + J.card = Fintype.card R + Fintype.card C := by
    change Fintype.card R ≤ S.card + (I.card + J.card - Fintype.card C) at size
    change Fintype.card C ≤ I.card + J.card at c
    omega
  refine ⟨S, I, J, mat, z, ?_, maximal, outside I, eq⟩
  intro T hT
  have := rectangle_bound hT z; omega

end MathlibExt.Combinatorics.ZeroRectangle
