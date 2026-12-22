/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Nonempty contiguous tilings of one finite word

There is one tiling of the empty word: no blocks. On reading a new first symbol,
start a singleton block, or extend the first existing block on its left. Hence every
internal letter boundary has a cut/no-cut choice. Empty blocks are unnecessary even
when comparing with definitions that permit them.
-/

public section
namespace List.WordTiling
variable {α : Type*}

/-- **A normalized tiling consists of nonempty blocks concatenating to the word.**
Positions are read left to right with no gap or overlap.

Source: contiguous-block partition convention used here. -/
@[expose] def Tiles (s : List α) (Q : List (List α)) := Q.flatten = s ∧ ∀ b ∈ Q, b ≠ []

private def addFront (x : α) (Q : List (List α)) :=
  ([x]::Q)::(match Q with | [] => [] | b::bs => [(x::b)::bs])

/-- **Enumerate the cuts of one word, not permutations of its letters or pieces.**
`tilings [] = [[]]`, and `tilings (x :: xs)` replaces each entry of `tilings xs` by the tiling that
starts with a new block `[x]` and, when there is a first block, also by the tiling that prepends `x`
to that block.

Source: cut/no-cut recursion for contiguous tilings, proved here. -/
def tilings : List α → List (List (List α))
  | [] => [[]]
  | x::xs => (tilings xs).flatMap (addFront x)

/-- **Exact membership in the cut enumeration.** The empty word and one-letter words
need no exceptional definition of a zero-length block.

Source: derived here (induction over the first symbol and first nonempty block). -/
theorem mem_tilings (s : List α) (Q : List (List α)) : Q ∈ tilings s ↔ Tiles s Q := by
  induction s generalizing Q with
  | nil =>
    simp only [tilings,mem_singleton]; constructor
    · rintro rfl; simp [Tiles]
    · rintro ⟨flat,ne⟩; cases Q with
      | nil => rfl
      | cons b bs => have h := ne b (.head _); simp_all
  | cons x xs ih =>
    rw [tilings,mem_flatMap]; constructor
    · rintro ⟨R,ok,m⟩; obtain ⟨flat,ne⟩ := (ih _).mp ok
      cases R with
      | nil => simp [addFront] at m; subst Q; simp [Tiles,← flat]
      | cons b bs =>
        have alternatives : Q = [x]::b::bs ∨ Q = (x::b)::bs := by simpa [addFront] using m
        rcases alternatives with rfl|rfl
        · exact ⟨by simp [← flat],by simpa using ne⟩
        · refine ⟨by simp [← flat],?_⟩; intro p h; rcases mem_cons.mp h with rfl|m
          · simp
          · exact ne _ (.tail _ m)
    · rintro ⟨flat,ne⟩; cases Q with
      | nil => simp at flat
      | cons b bs =>
        cases b with
        | nil => exact (ne _ (.head _) rfl).elim
        | cons y ys =>
          obtain ⟨rfl,rest⟩ := cons.inj flat; cases ys with
          | nil =>
            refine ⟨bs,(ih _).mpr ⟨rest,fun p m => ne _ (.tail _ m)⟩,?_⟩; simp [addFront]
          | cons z zs =>
            refine ⟨(z::zs)::bs,(ih _).mpr ⟨rest,?_⟩,by simp [addFront]⟩
            intro p m; rcases mem_cons.mp m with rfl|m
            · simp
            · exact ne _ (.tail _ m)

-- The same filter preserves a permutation between two block lists, even when equal blocks repeat
-- (`List.Perm.filter`).
/-- **Delete empty blocks from any partition.** Removing the empty blocks of `Q` gives a tiling of
`Q.flatten` into nonempty blocks with at most as many blocks as `Q`.

Source: derived here (normalization of the list-based common-partition predicate). -/
theorem trim (Q : List (List α)) : Tiles Q.flatten (Q.filter (fun b => !b.isEmpty)) ∧
    (Q.filter (fun b => !b.isEmpty)).length ≤ Q.length := by
  refine ⟨⟨?_,fun b m => by simpa using (mem_filter.mp m).2⟩,length_filter_le ..⟩
  induction Q with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih]

private theorem front_mass (t : ℕ) (x : α) (qs : List (List (List α)))
    (ne : ∀ Q ∈ qs, Q ≠ []) :
    ((qs.flatMap (addFront x)).map (fun Q => t^Q.length)).sum =
      (qs.map (fun Q => t^Q.length)).sum * (t+1) := by
  induction qs with
  | nil => simp
  | cons Q qs ih =>
    have next := ih (fun q m => ne q (.tail _ m)); have notnil := ne Q (.head _)
    cases Q with
    | nil => contradiction
    | cons b bs =>
      simp only [flatMap_cons,map_append,sum_append,next,map_cons,sum_cons,Nat.add_mul]
      congr 1

/-- **Cut polynomial of a nonempty word.** For a word `x :: xs` with `n` letters, the sum of `t^k`
over the entries of the list `tilings (x :: xs)`, where `k` is the number of blocks of each entry,
is `t*(t+1)^(n-1)`; at `t=1` the list has `2^(n-1)` entries.

Source: two choices at each internal boundary, counted with their block weights here. -/
theorem cut_polynomial (t : ℕ) (x : α) (xs : List α) :
    ((tilings (x::xs)).map (fun Q => t^Q.length)).sum = t*(t+1)^xs.length := by
  induction xs generalizing x with
  | nil => simp [tilings,addFront]
  | cons y ys ih =>
    rw [tilings,front_mass,ih,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    intro Q m eq; subst Q; have flat := ((mem_tilings ..).mp m).1; simp at flat

end List.WordTiling
