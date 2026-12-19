/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigdersonDesign
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Building constant-weight designs one coordinate at a time

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1)–(3), pp. 73–74. The exercise asks for existence and a polynomial-time
construction. The implemented deterministic selection and exact finite counting bounds are proved
here; no machine running time is inferred.
-/

open Finset

namespace Cslib.ConditionalDesignPacking

variable {α : Type*} [DecidableEq α]

/-- **Exact overlap count at fixed remaining weight.** Among $r$-subsets of $R$, choose
$i$ marked positions from $R∩T$ and $r-i$ unmarked positions from $R∖T$. The formula
requires $i≤r$; either binomial factor is zero if too many positions are requested.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1), p. 73, asks for a bound on intersections. Here each overlap class is
counted exactly on an arbitrary remaining ground set. -/
public theorem exact_overlap (R T : Finset α) {i r : ℕ} (hi : i ≤ r) :
    ((R.powersetCard r).filter fun X ↦ (X ∩ T).card = i).card =
      (R ∩ T).card.choose i * (R \ T).card.choose (r - i) := by
  rw [← card_powersetCard, ← card_powersetCard (r - i), ← card_product]
  apply card_bij (fun X _ ↦ (X ∩ T, X \ T))
  · intro X hX
    obtain ⟨⟨hR, hr⟩, ht⟩ := (mem_filter.trans (and_congr_left' mem_powersetCard)).mp hX
    have h := card_sdiff_add_card_inter X T
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_inter hR (Subset.rfl), ht⟩,
      mem_powersetCard.mpr ⟨fun _ hx ↦ mem_sdiff.mpr ⟨hR (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩,
        by dsimp; omega⟩⟩
  · intro X _ Y _ he
    simpa [sdiff_union_inter] using congrArg (fun p : Finset α × Finset α ↦ p.2 ∪ p.1) he
  · rintro ⟨U, V⟩ h
    obtain ⟨⟨hU, hu⟩, ⟨hV, hv⟩⟩ :=
      (and_congr mem_powersetCard mem_powersetCard).mp (mem_product.mp h)
    have h1 : U ⊆ T := hU.trans inter_subset_right
    have h2 : Disjoint V T := disjoint_of_subset_left hV disjoint_sdiff_self_left
    have he : (U ∪ V) ∩ T = U := by rw [union_inter_distrib_right, inter_eq_left.mpr h1,
      disjoint_iff_inter_eq_empty.mp h2, union_empty]
    refine ⟨U ∪ V, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hU.trans inter_subset_left)
      (hV.trans sdiff_subset), ?_⟩, by rw [he]; exact hu⟩, Prod.ext he ?_⟩
    · dsimp only at hu hv
      rw [card_union_of_disjoint (h2.symm.mono_left h1), hu, hv]; omega
    · ext x; simp only [mem_sdiff, mem_union]; grind [Finset.disjoint_left.mp h2]

/-- **Bad-completion numerator for one old block.** With $u$ marked and $v$ unmarked
undecided positions, quota $r$ and $t$ marks already selected, count completions whose
total overlap is at least $a$. This is an integer count, not a conditional probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1),(3), pp. 73–74, asks to control collisions and derandomize. The
hypergeometric tail with a fixed remaining quota is defined here. -/
@[expose] public def tail (u v r t a : ℕ) : ℕ := ∑ i ∈ range (r + 1),
  if a ≤ t + i then u.choose i * v.choose (r - i) else 0

/-- **Exact conditional overlap tail.** For disjoint chosen and undecided sets $S,R$, count
all size-$r$ completions hitting $T$ in at least $a$ places after union with $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1),(3), pp. 73–74, suggests using a collision expectation. This exact prefix
count partitions completions by their still-undecided hits. -/
public theorem tail_eq (S R T : Finset α) (r a : ℕ) (hd : Disjoint S R) :
    tail (R ∩ T).card (R \ T).card r (S ∩ T).card a =
      ∑ X ∈ R.powersetCard r, if a ≤ ((S ∪ X) ∩ T).card then 1 else 0 := by
  let f (X : Finset α) := (X ∩ T).card
  have hr (X) (hX : X ∈ R.powersetCard r) : f X ∈ range (r + 1) := by
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq
      (mem_powersetCard.mp hX).2))
  rw [← sum_fiberwise_of_maps_to hr]; unfold tail; apply sum_congr rfl; intro i hi
  have he (X) (hX : X ∈ (R.powersetCard r).filter fun X ↦ f X = i) :
      ((S ∪ X) ∩ T).card = (S ∩ T).card + i := by
    obtain ⟨hx, h⟩ := mem_filter.mp hX
    rw [union_inter_distrib_right, card_union_of_disjoint
      ((hd.mono_right (mem_powersetCard.mp hx).1).mono inter_subset_left inter_subset_left), ← h]
  rw [sum_congr rfl fun X hx ↦ congrArg (fun z : ℕ ↦ if a ≤ z then 1 else 0) (he X hx)]
  split_ifs <;> simp [f, exact_overlap R T (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- **Conditional collision potential, in counts.** For chosen positions $S$, undecided
positions $R$ disjoint from $S$, and $r$ further positions needed, sum bad-completion counts
over the list $L$ of old blocks. Dividing by $\binom{|R|}{r}$ gives the conditional expected
number of old blocks with overlap at least $a$, when the denominator is positive.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2, pp. 73–74, hints at counting bad earlier blocks. Here this potential is
evaluated by binomial sums rather than by enumerating blocks. -/
@[expose] public def cost (L : List (Finset α)) (a : ℕ) (S R : Finset α) (r : ℕ) : ℕ :=
  (L.map fun T ↦ tail (R ∩ T).card (R \ T).card r (S ∩ T).card a).sum

private theorem split_sum (f : Finset α → ℕ) (R : Finset α) (x : α) (hx : x ∉ R) (r : ℕ) :
    (∑ X ∈ (insert x R).powersetCard (r + 1), f X) =
      (∑ X ∈ R.powersetCard (r + 1), f X) + ∑ X ∈ R.powersetCard r, f (insert x X) := by
  rw [powersetCard_succ_insert hx, sum_union, sum_image]
  · intro X hX Y hY eqn
    have h1 : x ∉ X := fun h ↦ hx ((mem_powersetCard.mp hX).1 h)
    have h2 : x ∉ Y := fun h ↦ hx ((mem_powersetCard.mp hY).1 h)
    simpa [h1, h2] using congrArg (fun t : Finset α ↦ t.erase x) eqn
  · rw [Finset.disjoint_left]; intro X hX he
    obtain ⟨Y, _, rfl⟩ := mem_image.mp he
    exact hx ((mem_powersetCard.mp hX).1 (mem_insert_self _ _))

/-- **Splitting the potential at one fresh coordinate.** Let $x∉R$ and let $S$ be disjoint
from $R∪\{x\}$. For every list of old blocks, threshold $a$ and $r$, the potential with chosen
set $S$, undecided set $R∪\{x\}$ and quota $r+1$ equals the potential with chosen set $S$,
undecided set $R$ and quota $r+1$ (completions that skip $x$) plus the potential with chosen
set $S∪\{x\}$, undecided set $R$ and quota $r$ (completions that take $x$).

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(3), p. 74, asks for conditional expectations. The exact prefix update with
changing quota is proved here. -/
public theorem cost_split (L : List (Finset α)) (a : ℕ) (S R : Finset α) (x : α) (hx : x ∉ R)
    (hd : Disjoint S (insert x R)) (r : ℕ) : cost L a S (insert x R) (r + 1) =
      cost L a S R (r + 1) + cost L a (insert x S) R r := by
  have hs := hd.mono_right (subset_insert x R)
  have ht : Disjoint (insert x S) R := disjoint_insert_left.mpr ⟨hx, hs⟩
  induction L with
  | nil => rfl
  | cons T L ih =>
    simp only [cost, List.map_cons, List.sum_cons] at ih ⊢
    rw [tail_eq _ _ _ _ _ hd, split_sum _ _ _ hx, tail_eq _ _ _ _ _ hs, tail_eq _ _ _ _ _ ht, ih]
    simp [union_insert, insert_union]; omega

private theorem branch {x y u v : ℕ} (h : x + y < u + v) :
    ((0 < u ∧ x * v ≤ y * u) → x < u) ∧ (¬ (0 < u ∧ x * v ≤ y * u) → y < v) := by
  constructor
  · rintro ⟨hu, hc⟩; by_contra! hn
    have h' : y < v := by omega
    exact (not_lt_of_ge hc) ((Nat.mul_lt_mul_of_pos_right h' hu).trans_le
      (by simpa [mul_comm] using Nat.mul_le_mul_right v hn))
  · intro hf; by_contra! hv
    have hx : x < u := by omega
    exact hf ⟨by omega, (Nat.mul_le_mul hx.le hv).trans_eq (mul_comm _ _)⟩

/-- **Select a block without enumerating masks.** Given old blocks $L$, bad threshold $a$,
a list of undecided coordinates, chosen set $S$, and quota $r$, process the list in order.
For a positive quota, skip on a tie if skipping is feasible; compare the two conditional
means by cross-multiplying counts. At zero quota or an empty list return the current set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(3), p. 74, asks for derandomization. The fixed-quota binomial updates, tie
convention and implementation here are not given there. -/
@[expose] public def select (L : List (Finset α)) (a : ℕ) : List α → Finset α → ℕ → Finset α
  | [], S, _ => S
  | _ :: _, S, 0 => S
  | x :: xs, S, r + 1 =>
    let R := xs.toFinset
    let u := R.card.choose (r + 1)
    let v := R.card.choose r
    if 0 < u ∧ cost L a S R (r + 1) * v ≤ cost L a (insert x S) R r * u then
      select L a xs S (r + 1)
    else select L a xs (insert x S) r

private theorem leaf (L : List (Finset α)) (S R : Finset α) (a : ℕ)
    (h : cost L a S R 0 < 1) : ∀ T ∈ L, (S ∩ T).card < a := by
  induction L with
  | nil => simp
  | cons T L ih =>
    change tail _ _ 0 _ a + cost L a S R 0 < 1 at h
    have h' : (S ∩ T).card < a ∧ cost L a S R 0 = 0 := by simpa [tail] using h
    simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h'.1, ih (by omega)⟩

/-- **Correctness at any feasible prefix.** The remaining list has no duplicates and is
disjoint from the chosen set. If total bad-completion count is less than the number of
quota-$r$ completions, selection adds exactly $r$ elements and collides with no old block
at threshold $a$. This includes forced choices when a child has zero completions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(3), p. 74, asks for a conditional-expectation construction. Here the strict
success invariant is proved for each recursive subproblem. -/
public theorem select_spec (L : List (Finset α)) (a : ℕ) (xs : List α) (S : Finset α) (r : ℕ)
    (hn : xs.Nodup) (hd : Disjoint S xs.toFinset) (hc : cost L a S xs.toFinset r <
      xs.toFinset.card.choose r) :
    let U := select L a xs S r
    U.card = S.card + r ∧ ∀ T ∈ L, (U ∩ T).card < a := by
  induction xs generalizing S r with
  | nil =>
    cases r with
    | zero => exact ⟨by simp [select], leaf L S _ a (by simpa using hc)⟩
    | succ r => simp at hc
  | cons x xs ih =>
    cases r with
    | zero => exact ⟨by simp [select], leaf L S _ a (by simpa using hc)⟩
    | succ r =>
      have hx : x ∉ xs.toFinset := by simpa using hn.notMem
      rw [List.toFinset_cons] at hd hc
      rw [cost_split _ _ _ _ _ hx hd, card_insert_of_notMem hx, Nat.choose_succ_succ] at hc
      have hs := hd.mono_right (subset_insert x xs.toFinset)
      simp only [select]; split_ifs with e
      · exact ih S _ hn.of_cons hs ((branch (hc.trans_eq (add_comm _ _))).1 e)
      · have hS := (disjoint_insert_right.mp hd).1
        have h' := ih (insert x S) r hn.of_cons (disjoint_insert_left.mpr ⟨hx, hs⟩)
          ((branch (hc.trans_eq (add_comm _ _))).2 e)
        exact ⟨by rw [h'.1, card_insert_of_notMem hS]; omega, h'.2⟩

/-- **Ordered packing by conditional selection.** To obtain $m$ blocks of size $ℓ$ on $d$
coordinates, start with the empty list and prepend each new block selected in increasing
coordinate order. Outside the sufficient parameter range this still defines a list, without
a design guarantee.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1),(3), pp. 73–74, asks for a deterministic design. Here the exact conditional
numerator, rather than a full search, determines each bit. -/
@[expose] public def packing (d ℓ a : ℕ) : ℕ → List (Finset (Fin d))
  | 0 => []
  | m + 1 => let L := packing d ℓ a m; select L a (List.finRange d) ∅ ℓ :: L

private theorem root_cost {d ℓ : ℕ} (L : List (Finset (Fin d))) (a : ℕ)
    (h : ∀ T ∈ L, T.card = ℓ) : cost L a ∅ univ ℓ = L.length * tail ℓ (d - ℓ) ℓ 0 a := by
  induction L with
  | nil => simp [cost]
  | cons T L ih =>
    have ht := h T (by simp)
    change tail _ _ _ _ _ + cost L a ∅ univ ℓ = _
    rw [ih (fun t h' ↦ h t (by simp [h']))]; simp [card_sdiff, ht, Nat.succ_mul, add_comm]

/-- **Design under the exact tail criterion.** For ground size $d$, weight $ℓ$ and bad
threshold $a$, write $H$ for the
number of $ℓ$-subsets meeting a fixed $ℓ$-subset in at least $a$ places. If
$\max(0,m-1)H<\binom dℓ$, the constructed list has length $m$ and is a design with
intersection bound $\max(0,a-1)$. For $0<a≤ℓ$ this forces distinct blocks.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1),(3), pp. 73–74, asks for designs under a binomial-ratio bound. Here the
strict finite criterion uses the actual hypergeometric tail. -/
public theorem design {d ℓ a m : ℕ}
    (hm : (m - 1) * tail ℓ (d - ℓ) ℓ 0 a < d.choose ℓ) :
    let L := packing d ℓ a m
    L.length = m ∧ NisanWigdersonDesign.IsDesign d ℓ (a - 1) L := by
  induction m with
  | zero => exact ⟨rfl, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    let L := packing d ℓ a m
    have hind := ih (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le m 1)) (by simpa using hm))
    obtain ⟨hl, hb, hi⟩ := hind
    have members (T) (hT : T ∈ L) : T.card = ℓ := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hT; exact hb i
    have hfin : (List.finRange d).toFinset = univ := by ext; simp
    have hz : cost L a ∅ (List.finRange d).toFinset ℓ <
        (List.finRange d).toFinset.card.choose ℓ := by
      rw [hfin, root_cost L a members, card_univ, Fintype.card_fin]; simpa [L, hl] using hm
    have H := select_spec L a (List.finRange d) ∅ ℓ (List.nodup_finRange _) (by simp) hz
    let X := select L a (List.finRange d) ∅ ℓ
    change (X :: L).length = _ ∧ _
    refine ⟨by simpa [L] using congrArg Nat.succ hl, ?_, ?_⟩
    · intro i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · change (select L a (List.finRange d) ∅ ℓ).card = ℓ; simpa using H.1
      · exact hb j
    · intro i j hij; revert hij; refine Fin.cases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hne
      · exact (hne rfl).elim
      · exact Nat.le_pred_of_lt (H.2 _ (List.get_mem L j'))
      · rw [inter_comm]; exact Nat.le_pred_of_lt (H.2 _ (List.get_mem L i'))
      · exact hi i' j' (fun he ↦ hne (congrArg Fin.succ he))

private theorem tail_cover {d ℓ a : ℕ} (hal : a ≤ ℓ) (hd : ℓ ≤ d) :
    tail ℓ (d - ℓ) ℓ 0 a ≤ ℓ.choose a * (d - a).choose (ℓ - a) := by
  classical
  let U := (univ : Finset (Fin d))
  obtain ⟨T, _, hT⟩ := U.exists_subset_card_eq (by simpa [U] using hd)
  let C := U.powersetCard ℓ
  let marked := C.filter fun X ↦ a ≤ (X ∩ T).card
  have he : tail ℓ (d - ℓ) ℓ 0 a = marked.card := by
    simpa [U, C, marked, card_sdiff, hT] using tail_eq ∅ U T ℓ a (by simp)
  let cover (W : Finset (Fin d)) := C.filter (W ⊆ ·)
  have hsub : marked ⊆ (T.powersetCard a).biUnion cover := by
    intro X hX
    obtain ⟨hC, ha⟩ := mem_filter.mp hX
    obtain ⟨W, hw, hc⟩ := exists_subset_card_eq ha
    exact mem_biUnion.mpr ⟨W, mem_powersetCard.mpr ⟨hw.trans inter_subset_right, hc⟩,
      mem_filter.mpr ⟨hC, hw.trans inter_subset_left⟩⟩
  rw [he]
  refine (card_le_card hsub).trans (card_biUnion_le.trans_eq ?_)
  have size (W) (hw : W ∈ T.powersetCard a) : (cover W).card = (d - a).choose (ℓ - a) := by
    have hW := (mem_powersetCard.mp hw).2
    simpa [U, C, cover, hW] using card_filter_powersetCard_subset W U ℓ (subset_univ _)
      (by omega)
  rw [sum_congr rfl size]; simp [hT]

/-- **The binomial-ratio packing bound by deterministic selection.** For $0<a≤ℓ≤d$,
if $m{\binom{ℓ}{a}}^2≤\binom{d}{a}$, the returned list has $m$ size-$ℓ$ blocks whose distinct-index
intersections have size less than $a$. This includes equality in the ratio since the last
block has only $m-1$ predecessors. It makes no polynomial-time or asymptotic claim.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.6, Problem 3.2(1),(3), pp. 73–74, asks for the binomial-ratio existence bound and an efficient
construction. Here the finite bound is certified for the actual quota-aware algorithm; its
implementation cost is not analyzed. -/
public theorem ratio_design {d ℓ a m : ℕ} (ha : 0 < a) (hal : a ≤ ℓ) (hd : ℓ ≤ d)
    (hm : m * ℓ.choose a ^ 2 ≤ d.choose a) :
    let L := packing d ℓ a m
    L.length = m ∧ NisanWigdersonDesign.IsDesign d ℓ (a - 1) L ∧ L.Nodup := by
  suffices hbudget : (m - 1) * tail ℓ (d - ℓ) ℓ 0 a < d.choose ℓ by
    obtain ⟨hl, hgood⟩ := design hbudget
    refine ⟨hl, hgood, List.pairwise_iff_get.mpr ?_⟩
    intro i j hij he
    have hi := hgood.2 i j hij.ne
    rw [he, inter_self, hgood.1 j] at hi; omega
  obtain rfl | hpos := Nat.eq_zero_or_pos m
  · simpa using Nat.choose_pos hd
  have htail : tail ℓ (d - ℓ) ℓ 0 a * d.choose a ≤ ℓ.choose a ^ 2 * d.choose ℓ := by
    calc _ ≤ (ℓ.choose a * (d - a).choose (ℓ - a)) * d.choose a :=
           Nat.mul_le_mul_right _ (tail_cover hal hd)
         _ = ℓ.choose a * (d.choose a * (d - a).choose (ℓ - a)) := by ring
         _ = _ := by rw [← Nat.choose_mul hal]; ring
  have hlast := (Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hpos (by decide : 0 < 1))
    (pow_pos (Nat.choose_pos hal) 2)).trans_le hm
  apply Nat.lt_of_mul_lt_mul_right (a := d.choose a)
  calc (m - 1) * tail ℓ (d - ℓ) ℓ 0 a * d.choose a ≤ ((m - 1) * ℓ.choose a ^ 2) * d.choose ℓ := by
         simpa [mul_assoc] using Nat.mul_le_mul_left (m - 1) htail
       _ < d.choose ℓ * d.choose a := by
         simpa [mul_comm (d.choose ℓ)] using Nat.mul_lt_mul_of_pos_right hlast (Nat.choose_pos hd)

end Cslib.ConditionalDesignPacking
