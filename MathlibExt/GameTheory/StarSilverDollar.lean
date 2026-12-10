/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.SpragueGrundyValues
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import MathlibExt.GameTheory.ChocolateBarNSPropertyExistsOfLtXor
import Batteries.Data.Nat.Bitwise.Lemmas
import Mathlib.Tactic

/-!
# Star Silver Dollar: a shared origin and independent gap heaps

Only cell zero is identified across arms. All other cells belong to a specific arm, including
cells with the same positive number on different arms. A position is assembled from a head on
each arm, followed by pairs of coins on any arm. The innermost coins remain an interacting game;
the attached pairs contribute Nim heaps, not extra shared-origin moves.

Source: Graham Farr and Nhan Bao Ho, [*The Sprague-Grundy function for some nearly disjunctive sums of Nim and Silver Dollar games*](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §2, Definition 1 and Theorem 2, pp. 6–9 (gap-heap form in the proof on p. 8).
-/

@[expose] public section

namespace MathlibExt.GameTheory.StarSilverDollar

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Arm coordinates for a star of strips.** With $m$ arms identified at cell zero, a head
specifies the nearest coin's coordinate on every arm and optionally its next coin. Each further
constructor appends two coins to the outside of its specified arm, inner coordinate first.
This groups all but the innermost one or two coins into pairs. Legality is imposed by `Valid`.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2 and §2, Definition 1, pp. 3–4, 6. -/
inductive Position (m : ℕ) where
  | head (first : Fin m → ℕ) (second : Fin m → Option ℕ)
  | pair (base : Position m) (arm : Fin m) (inner outer : ℕ)
  deriving DecidableEq

namespace Position

variable {m : ℕ}

/-- **Outermost occupied coordinate.** For a star position with $m$ arms, `rim p j` reads the
last coin on arm $j$ of the construction. On a valid board this is the largest occupied cell
number on that arm.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2 and §2, Definition 1, pp. 3–4, 6 (coordinate convention). -/
def rim : Position m → Fin m → ℕ
  | .head a b, j => (b j).getD (a j)
  | .pair p i _ y, j => if j = i then y else p.rim j

/-- **Legal star position.** At most one innermost coin may occupy the common zero cell. On each
arm, an optional second head coin must be farther out than the first, and every appended pair
must lie strictly beyond the preceding coins in increasing order. All coin coordinates are
natural numbers; each arm contains at least its first coin.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §§1.2, 2, pp. 3–4, 6. -/
def Valid : Position m → Prop
  | .head a b => (∀ i j, a i = 0 → a j = 0 → i = j) ∧
      ∀ i, (b i).elim True (fun z => a i < z)
  | .pair p i x y => p.Valid ∧ p.rim i < x ∧ x < y

private def firstFree (a : Fin m → ℕ) (i : Fin m) (z : ℕ) : Prop :=
  z ≠ 0 ∨ ∀ j, j ≠ i → a j ≠ 0

/-- **Star slides.** From a valid board on $m$ arms a player moves one coin toward zero on its
own arm, without passing another coin or landing on it. An inward slide of a first coin may
reach zero only when the other arms leave it free. The order and number of coins are unchanged.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2, pp. 3–4 (the shared-square move rule). -/
def slides : Position m → Finset (Position m)
  | .head a b => univ.biUnion fun i =>
      (((range (a i)).filter (fun z => z ≠ 0 ∨ ∀ j, j ≠ i → a j ≠ 0)).image
        (fun z => head (Function.update a i z) b)) ∪
      ((Ioo (a i) ((b i).getD 0)).image (fun z => head a (Function.update b i (some z))))
  | .pair p i x y => (p.slides.image (fun q => pair q i x y) ∪
      (Ioo (p.rim i) x).image (fun z => pair p i z y)) ∪
      (Ioo x y).image (fun z => pair p i x z)

private theorem head_cases {a : Fin m → ℕ} {b : Fin m → Option ℕ} {q : Position m}
    (h : q ∈ (head a b).slides) : ∃ i,
      (∃ z < a i, firstFree a i z ∧ head (Function.update a i z) b = q) ∨
      (∃ z, a i < z ∧ z < (b i).getD 0 ∧ head a (Function.update b i (some z)) = q) := by
  simpa [slides, firstFree, and_assoc] using h

private theorem pair_cases {p q : Position m} {i x y} (h : q ∈ (p.pair i x y).slides) :
    ((∃ r ∈ p.slides, pair r i x y = q) ∨ (∃ z, p.rim i < z ∧ z < x ∧ pair p i z y = q)) ∨
      ∃ z, x < z ∧ z < y ∧ pair p i x z = q := by
  simpa [slides, and_assoc, or_assoc] using h

private theorem valid_rim {p q : Position m} (hp : p.Valid) (hq : q ∈ p.slides) :
    q.Valid ∧ ∀ j, q.rim j ≤ p.rim j := by
  induction p generalizing q with
  | head a b =>
    obtain ⟨hzero, hord⟩ := hp
    obtain ⟨i, ⟨z, hz, hfree, rfl⟩ | ⟨z, hlow, hz, rfl⟩⟩ := head_cases hq
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro j k hj hk
        by_cases hji : j = i <;> by_cases hki : k = i
        · exact hji.trans hki.symm
        · subst j; rw [Function.update_self] at hj
          rw [Function.update_of_ne hki] at hk
          exact (hfree.resolve_left (not_not_intro hj) k hki hk).elim
        · subst k; rw [Function.update_self] at hk
          rw [Function.update_of_ne hji] at hj
          exact (hfree.resolve_left (not_not_intro hk) j hji hj).elim
        · exact hzero j k (by simpa [Function.update_of_ne hji] using hj)
            (by simpa [Function.update_of_ne hki] using hk)
      · intro j
        by_cases hj : j = i
        · subst j; have hh := hord i
          cases he : b i with
          | none => trivial
          | some w => simpa [he] using hz.trans (show a i < w by simpa [he] using hh)
        · simpa [Function.update_of_ne hj] using hord j
      · intro j; by_cases hj : j = i
        · subst j; cases he : b i <;> simp [rim, he, hz.le]
        · simp [rim, Function.update_of_ne hj]
    · refine ⟨⟨hzero, ?_⟩, ?_⟩
      · intro j; by_cases hj : j = i
        · subst j; simpa using hlow
        · simpa [Function.update_of_ne hj] using hord j
      · intro j; by_cases hj : j = i
        · subst j; cases he : b i with
          | none => simp [he] at hz
          | some w => simpa [rim, he] using (show z ≤ w by simpa [he] using hz.le)
        · simp [rim, Function.update_of_ne hj]
  | pair p i x y ih =>
    obtain ⟨hv, hL, hR⟩ := hp
    rcases pair_cases hq with (⟨r, hr, rfl⟩ | ⟨z, hz, hx, rfl⟩) | ⟨z, hx, hy, rfl⟩
    · obtain ⟨hrv, hle⟩ := ih hv hr
      exact ⟨⟨hrv, (hle i).trans_lt hL, hR⟩, fun j => by simp [rim]; split <;> simp_all⟩
    · exact ⟨⟨hv, hz, hx.trans hR⟩, fun _ => le_rfl⟩
    · exact ⟨⟨hv, hL, hx⟩, fun j => by by_cases he : j = i <;> simp [rim, he, hy.le]⟩

/-- **Coordinate rank.** For any encoded position on $m$ arms, sum all coin coordinates,
counting only present coins (a missing second head coin contributes zero).

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §§1.1–1.2, pp. 2–4. The coordinate-rank termination bound is proved here. -/
def rank : Position m → ℕ
  | .head a b => (∑ i, a i) + ∑ j, (b j).getD 0
  | .pair p _ x y => p.rank + x + y

private theorem sum_drop {f g : Fin m → ℕ} (i : Fin m) (hi : g i < f i)
    (h : ∀ j, j ≠ i → g j = f j) : (∑ j, g j) < ∑ j, f j :=
  sum_lt_sum (fun j _ => if hj : j = i then hj ▸ hi.le else (h j hj).le) ⟨i, mem_univ i, hi⟩

/-- **A slide strictly reduces the coordinate rank.** On a star with $m$ arms, a move from any
encoded position to a listed successor strictly reduces the sum of coin coordinates. For valid
positions this supplies a termination measure for the normal-play rules.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §1.2, pp. 3–4; the rank inequality is proved here. -/
theorem rank_lt {p q : Position m} (hq : q ∈ p.slides) : q.rank < p.rank := by
  induction p generalizing q with
  | head a b =>
    obtain ⟨i, ⟨z, hz, -, rfl⟩ | ⟨z, -, hz, rfl⟩⟩ := head_cases hq
    · have h := sum_drop (f := a) (g := Function.update a i z) i (by simpa using hz)
        (fun j hj => Function.update_of_ne hj ..)
      simpa [rank] using h
    · have h := sum_drop (f := fun j => (b j).getD 0)
        (g := fun j => (Function.update b i (some z) j).getD 0) i (by simpa using hz)
        (fun j hj => by rw [Function.update_of_ne hj])
      simpa [rank] using h
  | pair p i x y ih =>
    rcases pair_cases hq with (⟨r, hr, rfl⟩ | ⟨z, -, hx, rfl⟩) | ⟨z, -, hy, rfl⟩ <;>
      simp only [rank] <;> first | exact Nat.add_lt_add_right (Nat.add_lt_add_right (ih hr) _) _
                                 | omega

/-- **Star strip game.** For $m$ arms a valid starting board records at least one coin per arm;
only the origin is shared. The players use `slides` in alternation. Having no move on one's
turn loses. The finite successor set and decreasing rank define an impartial game.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §§1.1–1.2, pp. 2–4. -/
def game (p : Position m) : ImpartialGame where
  Pos := Position m
  eqDec := inferInstance
  moves := slides
  rank := rank
  rank_lt := fun _ _ h => rank_lt h
  start := p

private noncomputable def value (p : Position m) : ℕ := (sprague_grundy p.game).choose

private theorem value_spec (p : Position m) : SpragueGrundy.Equiv p.game (nimHeap p.value) :=
  (sprague_grundy p.game).choose_spec

private theorem option_spec (p : Position m) :
    (∀ q ∈ p.slides, q.value ≠ p.value) ∧ ∀ k < p.value, ∃ q ∈ p.slides, q.value = k := by
  have h := spragueGrundyValue_eq_mex_options p.game _ p.value_spec
  constructor
  · intro q hq he; exact h.1 q hq (he ▸ q.value_spec)
  · intro k hk; obtain ⟨q, hq, he⟩ := h.2 k hk
    exact ⟨q, hq, ((equiv_nimHeap_iff_eq_of_equiv_nimHeap q.value_spec k).1 he).symm⟩

/-- **Head star.** Keep only the innermost one or two coins of each arm of a valid position,
removing the outer pairs. Thus an odd arm retains its first coin and an even arm its first two;
there is always a coin on each arm. The remaining arms still share cell zero.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §2, Definition 1, p. 6. -/
def heads : Position m → Position m
  | .head a b => .head a b
  | .pair p _ _ _ => p.heads

/-- **Heap contribution outside the head.** For a valid star board, xor one gap for every
appended pair on every arm. Its inner and outer coordinates $x<y$ contribute the number of
intervening empty cells. For all naturals the subtraction $y-x-1$ denotes $\max(y-x-1,0)$;
a head with no appended pairs contributes zero.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §2, Theorem 2, pp. 6–9 (paired gaps in its proof, p. 8). -/
def tailXor : Position m → ℕ
  | .head _ _ => 0
  | .pair p _ x y => p.tailXor ^^^ (y - x - 1)

private theorem pair_value {p : Position m} (i : Fin m) {x y : ℕ} (hp : p.Valid)
    (hx : p.rim i < x) (hy : x < y) : (p.pair i x y).value = p.value ^^^ (y-x-1) := by
  generalize hr : (p.pair i x y).rank = r
  induction r using Nat.strong_induction_on generalizing p x y with
  | ind r ih =>
    let z := p.pair i x y
    let k := p.value ^^^ (y-x-1)
    have recurse {q : Position m} {u v : ℕ} (hmove : q.pair i u v ∈ z.slides)
        (hq : q.Valid) (hu : q.rim i < u) (hv : u < v) :
        (q.pair i u v).value = q.value ^^^ (v-u-1) :=
      ih _ (hr ▸ rank_lt hmove) hq hu hv rfl
    have avoid (q : Position m) (hm : q ∈ z.slides) : q.value ≠ k := by
      rcases pair_cases hm with (⟨b, h, rfl⟩ | ⟨u, hL, hR, rfl⟩) | ⟨v, hL, hR, rfl⟩
      · obtain ⟨hv, hle⟩ := valid_rim hp h
        rw [recurse hm hv ((hle i).trans_lt hx) hy]
        exact fun he => (option_spec p).1 b h (Nat.xor_left_inj.mp he)
      · rw [recurse hm hp hL (hR.trans hy)]
        exact fun he => by have := Nat.xor_right_inj.mp he; omega
      · rw [recurse hm hp hx hL]
        exact fun he => by have := Nat.xor_right_inj.mp he; omega
    have reach (t : ℕ) (ht : t < k) : ∃ q ∈ z.slides, q.value = t := by
      rcases HasNSProperty.exists_of_lt_xor (hasNSProperty_const p.value)
          (le_refl p.value) ht with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · obtain ⟨q, hq, he⟩ := (option_spec p).2 a ha
        have hm : q.pair i x y ∈ z.slides :=
          mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hq))
        obtain ⟨hv, hle⟩ := valid_rim hp hq
        exact ⟨_, hm, by rw [recurse hm hv ((hle i).trans_lt hx) hy, he]⟩
      · let v := x+1+b
        have hmem : v ∈ Ioo x y := mem_Ioo.mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩
        have hm : p.pair i x v ∈ z.slides := mem_union_right _ (mem_image_of_mem _ hmem)
        exact ⟨_, hm, by rw [recurse hm hp hx (mem_Ioo.mp hmem).1, min_self,
          show v-x-1 = b by dsimp [v]; omega]⟩
    rcases lt_trichotomy z.value k with hlt | he | hgt
    · obtain ⟨q, hq, he⟩ := reach _ hlt
      exact ((option_spec z).1 q hq he).elim
    · exact he
    · obtain ⟨q, hq, he⟩ := (option_spec z).2 _ hgt
      exact (avoid q hq he).elim

/-- **Head-star decomposition with independent heaps.** For a valid finite star position $p$
with one or more ordinary coins on every arm and only cell zero shared, there is a unique $h$
such that the normal-play head star (one innermost coin on odd arms, two on even arms) is
equivalent to a Nim heap of size $h$ and the full position to the heap of size $h$ xor `tailXor p`.
Each successive outer pair $x<y$ contributes $\max(y-x-1,0)$, its empty-cell count. Equivalence
means the same outcome after addition of any impartial game; it is not a bijection of moves.

Source: Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1),
23 February 2017, §2, Definition 1 and Theorem 2, pp. 6–9: the head-star formula on p. 7 and
its Nim-heap formulation on p. 8. The shared-origin coordinate version is proved here. -/
theorem equiv_nimHeap_head_xor_tail (p : Position m) (hp : p.Valid) :
    ∃! h : ℕ, SpragueGrundy.Equiv p.heads.game (nimHeap h) ∧
      SpragueGrundy.Equiv p.game (nimHeap (h ^^^ p.tailXor)) := by
  have calcValue : ∀ (q : Position m), q.Valid → q.value = q.heads.value ^^^ q.tailXor := by
    intro q hv
    induction q with
    | head a b => simp [heads, tailXor]
    | pair s i x y ih =>
      obtain ⟨hvs, hx, hy⟩ := hv
      rw [pair_value i hvs hx hy, ih hvs, heads, tailXor, Nat.xor_assoc]
  refine ⟨p.heads.value, ⟨p.heads.value_spec, ?_⟩, fun h hh => ?_⟩
  · rw [← calcValue p hp]; exact p.value_spec
  · exact (equiv_nimHeap_iff_eq_of_equiv_nimHeap p.heads.value_spec h).1 hh.1

end Position

end MathlibExt.GameTheory.StarSilverDollar
