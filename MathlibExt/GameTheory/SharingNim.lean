/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorization.Basic
public import MathlibExt.GameTheory.SpragueGrundyValues
import Mathlib.Tactic

/-!
# Three-pile Sharing Nim

**Equal piles and the parity of a valuation.**
For three natural pile sizes, sharing transfers tokens toward the smaller pile without letting
it overtake the donor. Under normal play the losing triples are the constant triples and the
triples with two equal entries for which the positive gap has even $2$-adic valuation.
Common translations and reflection of all pile sizes preserve the full nimber.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), Lemma 1 and Theorems 1–2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SharingNim

open Finset MetaMathlibExt MetaMathlibExt.SpragueGrundy

/-- **Three unordered piles in sorted coordinates.**
A board consists of three natural numbers $a,x,y$ encoding the three pile sizes in ascending
order as $a,a+x,a+x+y$. Repetitions and zero sizes are allowed. The two gaps distinguish
three equal piles ($x=y=0$) from positions with just one repeated size.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1; the difference coordinates are used here. -/
structure Board where
  base : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

/-- **The pair of piles used for a transfer.**
For three heaps in sorted order, select the smaller two, the larger two, or the two extremes.
The donor is always the larger member of the pair. Equal pairs cannot make a positive transfer.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, sharing rule. -/
inductive Pair | lower | upper | outer deriving DecidableEq, Repr

/-- **Difference in sizes of a chosen pair.**
For a board of three natural pile sizes and a selected pair of piles, return the larger
size minus the smaller, or zero for equal sizes.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, for the transfer rule; the encoding is defined here. -/
def gap (p : Board) : Pair → ℕ
  | .lower => p.x
  | .upper => p.y
  | .outer => p.x + p.y

-- For an extreme-to-extreme transfer, the untouched middle heap can end up first or last.
/-- **Sorted board after a transfer.**
Given three sorted natural pile sizes, a selected pair $u\le v$ and a natural amount $t$
with $0<t$ and $2t\le v-u$, increase $u$ by $t$, decrease $v$ by $t$, and sort all three
sizes again. The formula uses natural differences $\max(a-b,0)$ and is used as a legal move
only for amounts satisfying these bounds.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, for the transfer rule; the encoding is defined here. -/
def after (p : Board) (t : ℕ) : Pair → Board
  | .lower => ⟨p.base + t, p.x - 2 * t, p.y + t⟩
  | .upper => ⟨p.base, p.x + t, p.y - 2 * t⟩
  | .outer =>
    if p.x < t then ⟨p.base + p.x, t - p.x, p.x + p.y - 2 * t⟩
    else if p.y < t then ⟨p.base + t, p.x + p.y - 2 * t, t - p.y⟩
    else ⟨p.base + t, p.x - t, p.y - t⟩

/-- **Followers for one pair.**
On a three-pile board $P$ of natural sizes and a fixed pair with difference $d$, enumerate
the sorted boards after transferring each natural amount from one through $\lfloor d/2\rfloor$.
The set is empty if $d<2$.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, for the transfer rule; the encoding is defined here. -/
def choices (p : Board) (k : Pair) := (Icc 1 (gap p k / 2)).image (after p · k)

private theorem shrinks (p : Board) (k : Pair) {t : ℕ} (ht : 0 < t) (le : 2 * t ≤ gap p k) :
    (after p t k).x + (after p t k).y < p.x + p.y := by
  cases k <;> simp only [gap, after] at * <;> (try split_ifs) <;> (try simp only at *) <;> omega

/-- **Normal play by order-preserving transfers.**
From a starting board $P$ of three natural sizes, a move picks two heaps of sizes $u<v$ and
moves a natural $t>0$ tokens from $v$ to $u$ provided $2t\le v-u$. The resulting sizes are
$u+t,v-t$ and the unchanged third size, sorted again. Thus equality after sharing is legal,
but reversal is not. The mover with no legal transfer loses.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1; equivalent sorted option sets are constructed here. -/
abbrev game (P : Board) : ImpartialGame where
  Pos := Board
  eqDec := inferInstance
  moves p := choices p .lower ∪ choices p .upper ∪ choices p .outer
  rank p := p.x + p.y
  rank_lt := by
    intro p q h
    simp only [mem_union, choices, mem_image, mem_Icc] at h
    rcases h with ((⟨t,⟨ht, le⟩, rfl⟩ | ⟨t,⟨ht, le⟩, rfl⟩) | ⟨t,⟨ht, le⟩, rfl⟩) <;>
      apply shrinks _ _ ht (by omega)
  start := P

private abbrev move (p q : Board) := q ∈ (game p).moves p

private theorem legal {p q : Board} :
    move p q ↔ ∃ k t, 0 < t ∧ 2 * t ≤ gap p k ∧ after p t k = q := by
  simp only [move, game, mem_union, choices, mem_image, mem_Icc]
  constructor
  · rintro ((⟨t,⟨ht, le⟩, rfl⟩ | ⟨t,⟨ht, le⟩, rfl⟩) | ⟨t,⟨ht, le⟩, rfl⟩)
    · exact ⟨.lower, t, ht, by omega, rfl⟩
    · exact ⟨.upper, t, ht, by omega, rfl⟩
    · exact ⟨.outer, t, ht, by omega, rfl⟩
  · rintro ⟨k, t, ht, le, rfl⟩
    cases k
    · exact Or.inl (Or.inl ⟨t,⟨ht, by omega⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨t,⟨ht, by omega⟩, rfl⟩)
    · exact Or.inr ⟨t,⟨ht, by omega⟩, rfl⟩

/-- **Decoded sizes after a legal transfer.**
Fix natural sizes $a,a+x,a+x+y$, a selected pile pair, and a natural amount $t$ with
$2t$ at most the pair's size difference. After decoding the sorted successor, its three
sizes are a permutation of the original three with $t$ added at the destination and $t$
removed at the source. The untouched pile can switch places in the sorted order. The zero
amount leaves the board unchanged.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, sharing moves; the permutation check is proved here. -/
theorem after_piles (p : Board) (k : Pair) (t : ℕ) (le : 2 * t ≤ gap p k) :
    let a := p.base
    let b := a + p.x
    let c := b + p.y
    let q := after p t k
    [q.base, q.base + q.x, q.base + q.x + q.y].Perm (match k with
      | .lower => [a + t, b - t, c]
      | .upper => [a, b + t, c - t]
      | .outer => [a + t, b, c - t]) := by
  dsimp only
  cases k <;> simp only [gap] at le <;> simp only [after]
  · convert List.Perm.refl _ using 1; simp only [List.cons.injEq, true_and, and_true]; omega
  · convert List.Perm.refl _ using 1; simp only [List.cons.injEq, true_and, and_true]; omega
  · split_ifs
    · convert List.Perm.swap (p.base + t) (p.base + p.x) [p.base + p.x + p.y - t] using 1;
        simp only [List.cons.injEq, true_and, and_true]; omega
    · convert List.Perm.cons (p.base + t)
        (List.Perm.swap (p.base + p.x) (p.base + p.x + p.y - t) [])
        using 1; simp only [List.cons.injEq, true_and, and_true]; omega
    · convert List.Perm.refl _ using 1; simp only [List.cons.injEq, true_and, and_true]; omega

-- The span of equal-ended losing candidates can only change to another repeated-size
-- position by being halved. A nonzero double and its half have opposite valuation parity.
private def good (n : ℕ) := n.factorization 2 % 2 = 0

private theorem double {t : ℕ} (ht : 0 < t) : good (2 * t) ↔ ¬ good t := by
  unfold good
  rw [Nat.factorization_mul (by decide) ht.ne', Finsupp.add_apply, Nat.prime_two.factorization_self]
  omega

private theorem halve {n : ℕ} (h : ¬ good n) : ∃ t, 0 < t ∧ n = 2 * t ∧ good t := by
  have hn : n ≠ 0 := by rintro rfl; exact h (by simp [good])
  have div : 2 ∣ n := by
    by_contra hd; exact h (by simp [good, Nat.factorization_eq_zero_of_not_dvd hd])
  obtain ⟨t, rfl⟩ := div
  have pos : 0 < t := by omega
  exact ⟨t, pos, rfl, by simpa only [double pos, not_not] using h⟩

private def target (p : Board) := (p.x = 0 ∨ p.y = 0) ∧ good (p.x + p.y)

private theorem avoid {p q : Board} (h : target p) (hm : move p q) : ¬ target q := by
  obtain ⟨k, t, ht, le, rfl⟩ := legal.mp hm
  rintro ⟨touch, hq⟩
  obtain ⟨old, hp⟩ := h
  suffices p.x + p.y = 2 * t ∧ (after p t k).x + (after p t k).y = t by
    rw [this.1, double ht] at hp; rw [this.2] at hq; exact hp hq
  cases k <;> simp only [gap, after] at * <;> (try split_ifs at *) <;>
    (try simp only at *) <;> omega

private theorem reach {p : Board} (hn : ¬ target p) : ∃ q, move p q ∧ target q := by
  have pick (t : ℕ) (ht : 0 < t) (le : 2 * t ≤ p.x + p.y) (hq : target (after p t .outer)) :
      ∃ q, move p q ∧ target q := ⟨_, legal.mpr ⟨.outer, t, ht, le, rfl⟩, hq⟩
  let a := min p.x p.y
  let b := max p.x p.y
  have split : a + b = p.x + p.y := by dsimp [a, b]; omega
  have ord : a ≤ b := by dsimp [a, b]; omega
  by_cases par : good (b - a)
  · have pos : 0 < a := by
      by_contra! hz
      apply hn; refine ⟨by dsimp [a] at hz; omega, ?_⟩
      rwa [show p.x + p.y = b - a by omega]
    apply pick a pos (by omega)
    have ax : a ≤ p.x := min_le_left ..
    have ay : a ≤ p.y := min_le_right ..
    simp only [after, ite_eq_right ax.not_gt, ite_eq_right ay.not_gt, target]
    refine ⟨by dsimp [a]; omega, ?_⟩
    rwa [show p.x - a + (p.y - a) = b - a by omega]
  · obtain ⟨t, ht, e, ok⟩ := halve par
    apply pick (a + t) (by omega) (by omega)
    unfold target after
    split_ifs <;> refine ⟨by dsimp [a, b] at *; omega, ?_⟩ <;>
      convert ok using 1 <;> dsimp [a, b] at * <;> omega

/-- **The losing triples in gap coordinates.**
Let $a,x,y$ be natural numbers and sort the pile sizes as $a,a+x,a+x+y$. This position loses
under normal play exactly when all piles agree, or two piles agree and the positive difference
$d=x+y$ between the largest and smallest has even $2$-adic valuation. Equivalently, in the
second case $d=2^{2k}(2\ell+1)$ for natural $k,\ell$. Adding a common offset does not change
the test. In particular the all-equal case does not require assigning a valuation to zero.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §3, Theorem 2, pp. 8–9; the equal-gap case in the reachability
argument is included explicitly. -/
theorem losing_iff (a x y : ℕ) :
    IsP (game ⟨a, x, y⟩) ⟨a, x, y⟩ ↔ (x = 0 ∧ y = 0) ∨
      ((x = 0 ∨ y = 0) ∧ 0 < x + y ∧ (x + y).factorization 2 % 2 = 0) := by
  have H (p : Board) : IsP (game p) p ↔ target p := by
    induction p using (measure (fun p : Board => p.x + p.y)).wf.induction with
    | h p ih =>
      rw [isP_iff]; constructor
      · intro h; by_contra hn
        obtain ⟨q, hm, hq⟩ := reach hn
        exact h q hm ((ih q ((game p).rank_lt p q hm)).mpr hq)
      · intro hp q hm hq
        exact avoid hp hm ((ih q ((game p).rank_lt p q hm)).mp hq)
  rw [H]; unfold target good; dsimp only
  by_cases h : x + y = 0
  · simp_all
  · omega

/-- **Grundy value of the sharing game.**
For any board $P$ representing three natural pile sizes, its nimber is the unique natural
$g$ for which normal play on $P$ is equivalent to a Nim heap of size $g$. This value is for
the full set of order-preserving transfers, not just for moves equalizing a pair.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §§1–2, for the game and its Sprague–Grundy function. -/
noncomputable def nimber (p : Board) : ℕ := Classical.choose (sprague_grundy (game p))

private theorem val_spec (p : Board) : SpragueGrundy.Equiv (game p) (nimHeap (nimber p)) :=
  Classical.choose_spec (sprague_grundy (game p))

private theorem move_ne {p q : Board} (hm : move p q) : nimber q ≠ nimber p := by
  intro eq
  exact (spragueGrundyValue_eq_mex_options (game p) _ (val_spec p)).1 q hm (eq ▸ val_spec q)

private theorem lower_move {p : Board} {g : ℕ} (h : g < nimber p) :
    ∃ q, move p q ∧ nimber q = g := by
  obtain ⟨q, hq, eq⟩ := (spragueGrundyValue_eq_mex_options (game p) _ (val_spec p)).2 g h
  exact ⟨q, hq,((equiv_nimHeap_iff_eq_of_equiv_nimHeap (val_spec q) g).mp eq).symm⟩

/-- **Testing a candidate nimber by its legal followers.**
For every board $P$ of three natural pile sizes and every natural $g$, the position has
nimber $g$ exactly when no legal transfer has value $g$ and each natural $h<g$ occurs as a
follower value. This criterion includes the empty option set at a terminal position.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), §1, for mex; the criterion uses the legal sharing options. -/
theorem nimber_eq_iff (p : Board) (g : ℕ) : nimber p = g ↔
    (∀ q ∈ (game p).moves p, nimber q ≠ g) ∧
      ∀ j < g, ∃ q ∈ (game p).moves p, nimber q = j := by
  constructor
  · rintro rfl; exact ⟨fun _ hm => move_ne hm, fun _ hj => lower_move hj⟩
  · rintro ⟨avoid', reach'⟩
    rcases lt_trichotomy (nimber p) g with lt | eq | gt
    · obtain ⟨q, hm, hq⟩ := reach' _ lt; exact (move_ne hm hq).elim
    · exact eq
    · obtain ⟨q, hm, hq⟩ := lower_move gt; exact (avoid' q hm hq).elim

private def Related (p q : Board) :=
  (p.x = q.x ∧ p.y = q.y) ∨ (p.x = q.y ∧ p.y = q.x)

private theorem related_comm {p q : Board} (h : Related p q) : Related q p := by
  unfold Related at *; tauto

private def reverse : Pair → Pair
  | .lower => .upper
  | .upper => .lower
  | .outer => .outer

private theorem match_move {p q p' : Board} (h : Related p q) (hm : move p p') :
    ∃ q', move q q' ∧ Related p' q' := by
  obtain ⟨k, t, ht, le, rfl⟩ := legal.mp hm
  obtain ⟨a, x, y⟩ := p; obtain ⟨b, u, v⟩ := q
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> dsimp only at hx hy <;> subst u <;> subst v
  · refine ⟨_, legal.mpr ⟨k, t, ht, by cases k <;> exact le, rfl⟩, Or.inl ?_⟩
    cases k <;> simp only [after] <;> (try split_ifs) <;> simp
  · refine ⟨_, legal.mpr ⟨reverse k, t, ht,?_, rfl⟩, Or.inr ?_⟩
    · cases k <;> simpa only [gap, reverse, Nat.add_comm] using le
    · cases k <;> simp only [gap, after, reverse] at * <;> (try split_ifs at *) <;>
        constructor <;> dsimp only <;> omega

private theorem match_value (p q : Board) (h : Related p q) : nimber p = nimber q := by
  induction p using (measure (fun p : Board => p.x + p.y)).wf.induction generalizing q with
  | h p ih =>
    rcases lt_trichotomy (nimber p) (nimber q) with lt | eq | gt
    · obtain ⟨q', hq, eq⟩ := lower_move lt
      obtain ⟨p', hp, hr⟩ := match_move (related_comm h) hq
      exact (move_ne hp ((ih p' ((game p).rank_lt _ _ hp) q' (related_comm hr)).trans eq)).elim
    · exact eq
    · obtain ⟨p', hp, eq⟩ := lower_move gt
      obtain ⟨q', hq, hr⟩ := match_move h hp
      exact (move_ne hq ((ih p' ((game p).rank_lt _ _ hp) q' hr).symm.trans eq)).elim

/-- **Translation and complement symmetry of all nimbers.**
Let $a,b,x,y$ be natural numbers. For the original pile sizes $a,a+x,a+x+y$, either replacing
the common baseline $a$ by $b$, or doing so and swapping the two successive gaps, leaves the
full nimber unchanged. With $a=b=0$, the reflected triple is $0,y,x+y$; this compares every
normalized position with its complement, not merely the losing positions.

Source: N. B. Ho, [*Three-pile Sharing Nim and the quadratic time winning strategy*](https://arxiv.org/pdf/1506.06961v2),
arXiv:1506.06961v2 (11 May 2016), Lemma 1 and §2, Theorem 1; simultaneous changes of the
baseline are included here. -/
theorem nimber_symmetries (a b x y : ℕ) :
    nimber ⟨a, x, y⟩ = nimber ⟨b, x, y⟩ ∧ nimber ⟨a, x, y⟩ = nimber ⟨b, y, x⟩ :=
  ⟨match_value _ _ (Or.inl ⟨rfl, rfl⟩), match_value _ _ (Or.inr ⟨rfl, rfl⟩)⟩

end MathlibExt.GameTheory.SharingNim
