/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic

/-! # A shared cake cut that may move without revising the other cuts -/

@[expose] public section
namespace MathlibExt.GameTheory.OrderedCakeBoundary

/-- **Ordered acceptable grid pieces with prescribed internal cuts.** A participant has
an earliest acceptable end marker $f(x)$ when its piece starts at $x$. An endpoint $y$
is allowed exactly when it is at least both $x$ and $f(x)$. Each marker is nondecreasing
in the start; an impossible request may be encoded by a marker beyond the cake. For a
nonempty group in fixed order, list all but the last marker, then the last one separately.
The internal cuts specify actual consecutive pieces from the given start to the given end.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, defines fairness
through each participant's share. The ordered grid marker test is defined here. -/
def Serves : List (ℕ → ℕ) → (ℕ → ℕ) → ℕ → List ℕ → ℕ → Prop
  | [], g, x,[], y => max x (g x) ≤ y
  | f::fs, g, x, z::zs, y => max x (f x) ≤ z ∧ Serves fs g z zs y
  | _, _, _, _, _ => False

private def earliest : List (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ
  | [], g, x => max x (g x)
  | f::fs, g, x => earliest fs g (max x (f x))

private theorem extend (fs : List (ℕ → ℕ)) (g) (hm : ∀ f ∈ fs, Monotone f) (gm : Monotone g)
    {x y x' y'} (cuts) (h : Serves fs g x cuts y) (lx : x' ≤ x) (ry : y ≤ y') :
    Serves fs g x' cuts y' := by
  induction fs generalizing x x' cuts with
  | nil => cases cuts with
           | nil => exact ((max_le_max lx (gm lx)).trans h).trans ry
           | cons => exact h.elim
  | cons f fs ih => cases cuts with
                    | nil => exact h.elim
                    | cons z zs =>
                      exact ⟨(max_le_max lx (hm f (by simp) lx)).trans h.1,
                        ih (fun k hk => hm k (by simp [hk])) zs h.2 le_rfl⟩

private theorem test (fs : List (ℕ → ℕ)) (g) (hm : ∀ f ∈ fs, Monotone f) (gm : Monotone g)
    (x y) : (∃ cuts, Serves fs g x cuts y) ↔ earliest fs g x ≤ y := by
  induction fs generalizing x with
  | nil => constructor
           · rintro ⟨cuts, h⟩; cases cuts with
             | nil => exact h
             | cons => exact h.elim
           · intro h; exact ⟨[], h⟩
  | cons f fs ih =>
    have hfs : ∀ k ∈ fs, Monotone k := fun k hk => hm k (by simp [hk])
    constructor
    · rintro ⟨cuts, h⟩; cases cuts with
      | nil => exact h.elim
      | cons z zs => exact (ih hfs _).1 ⟨zs, extend fs g hfs gm zs h.2 h.1 le_rfl⟩
    · intro h; obtain ⟨cs, ok⟩ := (ih hfs _).2 h; exact ⟨max x (f x)::cs, le_rfl, ok⟩

/-- **Extreme cuts certify one fixed plan for an entire uncertainty interval.** Two
nonempty ordered groups divide the integer grid from zero to $N$. Their shared boundary
can be set to any $k$ from $l$ through $u$, inclusive. A single set of other cuts serves
every such $k$ if and only if the left group's earliest greedy endpoint from zero is at
most $l$ and the right group's earliest greedy endpoint from $u$ is at most $N$. Thus
allowing the other cuts to depend on $k$ cannot rescue an otherwise infeasible interval.
Marks may coincide and a group can consist of just one participant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, describes fair
interval shares. The fixed-cut uncertainty certificate is proved here. -/
theorem movable (L R : List (ℕ → ℕ)) (a b : ℕ → ℕ) (lm : ∀ f ∈ L, Monotone f)
    (rm : ∀ f ∈ R, Monotone f) (am : Monotone a) (bm : Monotone b) (l u N : ℕ) (band : l ≤ u) :
    let endAt := fun (fs : List (ℕ → ℕ)) (last : ℕ → ℕ) (x : ℕ) =>
      let z := fs.foldl (fun y f => max y (f y)) x; max z (last z)
    ((∃ X Y, ∀ k ∈ Set.Icc l u, Serves L a 0 X k ∧ Serves R b k Y N) ↔
      endAt L a 0 ≤ l ∧ endAt R b u ≤ N) ∧
      ((∀ k ∈ Set.Icc l u, ∃ X Y, Serves L a 0 X k ∧ Serves R b k Y N) ↔
        ∃ X Y, ∀ k ∈ Set.Icc l u, Serves L a 0 X k ∧ Serves R b k Y N) := by
  intro endAt
  have eq (fs : List (ℕ → ℕ)) g x : endAt fs g x=earliest fs g x := by
    induction fs generalizing x with
    | nil => rfl
    | cons f fs ih => exact ih (max x (f x))
  have need (h : ∀ k ∈ Set.Icc l u, ∃ X Y, Serves L a 0 X k ∧ Serves R b k Y N) :
      endAt L a 0 ≤ l ∧ endAt R b u ≤ N := by
    obtain ⟨x, _, hx, _⟩ := h l ⟨le_rfl, band⟩; obtain ⟨_, y, _, hy⟩ := h u ⟨band, le_rfl⟩
    rw [eq, eq R]; exact ⟨(test L a lm am 0 l).1 ⟨x, hx⟩, (test R b rm bm u N).1 ⟨y, hy⟩⟩
  have make (h : endAt L a 0 ≤ l ∧ endAt R b u ≤ N) :
      ∃ X Y, ∀ k ∈ Set.Icc l u, Serves L a 0 X k ∧ Serves R b k Y N := by
    rw [eq, eq R] at h
    obtain ⟨x, hx⟩ := (test L a lm am 0 l).2 h.1; obtain ⟨y, hy⟩ := (test R b rm bm u N).2 h.2
    exact ⟨x, y, fun _ hk => ⟨extend L a lm am x hx le_rfl hk.1, extend R b rm bm y hy hk.2 le_rfl⟩⟩
  constructor
  · exact ⟨fun ⟨x, y, h⟩ => need (fun k hk => ⟨x, y, h k hk⟩), make⟩
  · exact ⟨fun h => make (need h), fun ⟨x, y, h⟩ k hk => ⟨x, y, h k hk⟩⟩

end MathlibExt.GameTheory.OrderedCakeBoundary
