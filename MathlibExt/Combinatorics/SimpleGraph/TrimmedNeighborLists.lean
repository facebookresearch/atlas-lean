/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Partial lists and independently trimmed rows

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.32 and Proposition 5.33, pp. 154–155. When every label is retained, `full`
gives the full-containment criterion with a closed budget $b$; Vadhan’s strict threshold
$|T| < AK$ is recovered with $b = \lceil AK \rceil - 1$ only when $AK > 0$. At $K = 0$ the source
condition holds vacuously, while both sides of `full` are false for every budget. The partial and
heterogeneous quota statements, exact budget profile, and loss under trimming are proved here for
targets in the neighbor codomain.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.SimpleGraph.TrimmedNeighborLists

open Finset

variable {X D Y : Type*}

/-- **Output union after trimming.** For each chosen left vertex keep the labels specified by
its own mask. Collect the distinct endpoints of all retained labels, counting parallel edges
only once in the union. Masks outside the selected row set are irrelevant.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.32, p. 154; the source uses all labels, while this definition permits a
separate trimming on each row. -/
def reached [DecidableEq Y] (f : X → D → Y) (S : Finset X) (keep : X → Finset D) : Finset Y :=
  S.biUnion fun x ↦ (keep x).image (f x)

/-- **Rows meeting their quotas.**
For finitely many rows and labels, a row is listed at right set $T$ if at least $r(x)$ of its
labels end in $T$. Repeated endpoints still count separately here. Quota zero always qualifies; a
quota greater than the alphabet of labels cannot qualify.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; the proof tests subsets of the right alphabet at full
agreement. Variable partial quotas are defined here. -/
def listed [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (r : X → ℕ)
    (T : Finset Y) : Finset X := univ.filter fun x ↦ r x ≤ #{d | f x d ∈ T}

private lemma covers [DecidableEq Y] (f : X → D → Y) (S : Finset X) (keep : X → Finset D)
    (T : Finset Y) : reached f S keep ⊆ T ↔ ∀ x ∈ S, ∀ d ∈ keep x, f x d ∈ T := by
  constructor
  · intro h x hx d hd; exact h (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hd⟩)
  · intro h y hy; obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hy; obtain ⟨d,hd,rfl⟩ := mem_image.mp hh
    exact h x hx d hd

/-- **Local trimming certificate for a specified row set.** All rows of $S$ are listed at $T$
exactly when it is possible to retain exactly the required number of labels at each row of $S$
and have their entire union contained in $T$. Oversized quotas do not allow such a certificate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, proof of Proposition 5.33, p. 155; exact per-row label selection generalizes the
full-neighborhood containment used in the proof. -/
theorem witness [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (r : X → ℕ)
    (S : Finset X) (T : Finset Y) : S ⊆ listed f r T ↔
      ∃ keep : X → Finset D, (∀ x ∈ S, (keep x).card = r x) ∧ reached f S keep ⊆ T := by
  classical
  constructor
  · intro h
    have H x (hx : x ∈ S) := exists_subset_card_eq ((mem_filter.mp (h hx)).2)
    let keep x := if hx : x ∈ S then (H x hx).choose else ∅
    have hs x (hx : x ∈ S) : keep x ⊆ (univ.filter fun d ↦ f x d ∈ T) ∧ (keep x).card = r x := by
      simpa only [keep, dite_eq_left hx] using (H x hx).choose_spec
    exact ⟨keep, fun x hx ↦ (hs x hx).2, (covers ..).mpr fun x hx d hd ↦
      (mem_filter.mp ((hs x hx).1 hd)).2⟩
  · rintro ⟨keep,hk,ht⟩ x hx; apply mem_filter.mpr; refine ⟨mem_univ _, ?_⟩
    rw [← hk x hx]; apply card_le_card
    exact fun d hd ↦ mem_filter.mpr ⟨mem_univ _, (covers ..).mp ht x hx d hd⟩

/-- **Partial-list criterion for robust expansion.**
With finitely many rows and labels, every target of at most $b$ right vertices lists fewer than
$K$ rows if and only if every $K$-row set, under every trimming to the given row quotas, reaches
strictly more than $b$ vertices. There is no distinct-neighbor assumption.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; the book treats full agreement. The present equivalence is
for partial agreement thresholds and counts retained labels. -/
theorem trimming_iff [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (r : X → ℕ)
    (K b : ℕ) : (∀ T : Finset Y, T.card ≤ b → (listed f r T).card < K) ↔
      ∀ S : Finset X, S.card = K → ∀ keep, (∀ x ∈ S, (keep x).card = r x) →
        b < (reached f S keep).card := by
  constructor
  · intro h S hS keep hk; by_contra! hh
    have hs := (witness f r S _).mpr ⟨keep,hk,Subset.rfl⟩
    exact (h _ hh).not_ge (hS ▸ card_le_card hs)
  · intro h T ht; by_contra! hh
    obtain ⟨S,hS,hK⟩ := exists_subset_card_eq hh
    obtain ⟨keep,hk,hU⟩ := (witness f r S T).mp hS
    exact (h S hK keep hk).not_ge ((card_le_card hU).trans ht)

/-- **Minimum size over all legal trimmings.** Enumerate the $K$-row choices and masks with
exactly the prescribed quotas there; minimize their output union. The empty minimum is infinity,
so this also covers $K>|X|$ and other infeasible choices. For $K=0$ the empty union costs zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.32 and Proposition 5.33, pp. 154–155; this finite optimization with partial
quotas and an infeasibility convention is derived here. -/
def profile [Fintype X] [Fintype D] [DecidableEq X] [DecidableEq Y]
    (f : X → D → Y) (r : X → ℕ) (K : ℕ) : WithTop ℕ :=
  (univ.filter (fun p : Finset X × (X → Finset D) ↦
    p.1.card = K ∧ ∀ x ∈ p.1, (p.2 x).card = r x)).inf fun p ↦ ↑(reached f p.1 p.2).card

/-- **Largest list at a fixed right-set budget.** Enumerate targets of size at most $b$ in the
actual right alphabet $Y$ and maximize the number of rows meeting their individual quotas. The
empty target is among the choices even if the budget is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; here the partial lists are optimized over a closed integer
output budget. -/
def worst [Fintype X] [Fintype D] [Fintype Y] [DecidableEq Y] (f : X → D → Y) (r : X → ℕ)
    (b : ℕ) : ℕ := (univ.filter (fun T : Finset Y ↦ T.card ≤ b)).sup fun T ↦ (listed f r T).card

/-- **Exact inverse threshold of the two profiles.**
For finite row, label and right vertex sets, quotas $r$ and naturals $K, b$, $K \le$
`worst f r b` if and only if `profile f r K` $\le b$ in `WithTop ℕ`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, proof of Proposition 5.33, p. 155; the full-list witness is extended here to an exact
numerical duality for partial agreement. -/
theorem inverse_profile [Fintype X] [Fintype D] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (f : X → D → Y) (r : X → ℕ) (K b : ℕ) :
    K ≤ worst f r b ↔ profile f r K ≤ (b : WithTop ℕ) := by
  classical
  rw [← not_lt, ← not_lt]; apply not_congr
  have hm : worst f r b < K ↔ ∀ T : Finset Y, T.card ≤ b → (listed f r T).card < K := by
    let A := univ.filter (fun T : Finset Y ↦ T.card ≤ b)
    have hA : A.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
    obtain ⟨T, hT, hmax⟩ := exists_mem_eq_sup A hA (fun T ↦ (listed f r T).card)
    constructor
    · intro h U hu; exact (le_sup (f := fun T ↦ (listed f r T).card)
        (mem_filter.mpr ⟨mem_univ _, hu⟩)).trans_lt h
    · intro h; change A.sup _ < K; rw [hmax]; exact h T (mem_filter.mp hT).2
  rw [hm, trimming_iff]; unfold profile
  constructor
  · intro h; apply (Finset.lt_inf_iff (show (b : WithTop ℕ) < ⊤ from WithTop.coe_lt_top b)).mpr
    rintro ⟨S,k⟩ hp; obtain ⟨hs,hk⟩ := (mem_filter.mp hp).2
    exact_mod_cast h S hs k hk
  · intro h S hS k hk
    have H := (Finset.lt_inf_iff (show (b : WithTop ℕ) < ⊤ from WithTop.coe_lt_top b)).mp h
    exact_mod_cast H (S,k) (mem_filter.mpr ⟨mem_univ _, hS, hk⟩)

/-- **The untrimmed case.** At quota $|D|$ each selected row must retain every label. Thus the
partial-list criterion specializes to the ordinary neighborhood expansion criterion on exactly
$K$ rows: every target of size at most $b$ meets fewer than $K$ rows in all their labels if and
only if every set of exactly $K$ rows has more than $b$ distinct neighbors. With $b$ a closed
budget, this recovers the source's strict threshold “size below $AK$” through
$b = \lceil AK \rceil - 1$ only when $AK > 0$; at $K = 0$ both sides are false for every $b$,
whereas the source condition holds vacuously.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; targets lie in $[M]$ as in the proof, rather than
$[D]\times[M]$ as in the displayed statement. -/
theorem full [Fintype X] [Fintype D] [DecidableEq Y] (f : X → D → Y) (K b : ℕ) :
    (∀ T : Finset Y, T.card ≤ b → (listed f (fun _ ↦ Fintype.card D) T).card < K) ↔
      ∀ S : Finset X, S.card = K → b < (reached f S (fun _ ↦ univ)).card := by
  rw [trimming_iff]; constructor
  · intro h S hS; exact h S hS _ (by simp)
  · intro h S hS k hk
    have he : reached f S k = reached f S (fun _ ↦ univ) := by
      apply biUnion_congr rfl; intro x hx; rw [eq_univ_of_card _ (hk x hx)]
    rw [he]; exact h S hS

/-- **Attainment and infeasibility.** A finite minimizing trimmed union exists exactly when
at least $K$ rows have quotas within the label count. Otherwise the profile is infinity. In the
feasible case the theorem returns the actual selected rows and retained label sets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; the source discusses full agreement. The partial-quota
minimum and infeasibility cases are proved here. -/
theorem attainment [Fintype X] [Fintype D] [DecidableEq X]
    [DecidableEq Y] (f : X → D → Y) (r : X → ℕ) (K : ℕ) :
    if K ≤ #{x | r x ≤ Fintype.card D} then
      ∃ (S : Finset X) (k : X → Finset D), S.card = K ∧ (∀ x ∈ S, (k x).card = r x) ∧
        profile f r K = ↑(reached f S k).card
    else profile f r K = ⊤ := by
  classical
  let A := univ.filter (fun p : Finset X × (X → Finset D) ↦
    p.1.card = K ∧ ∀ x ∈ p.1, (p.2 x).card = r x)
  have hm p : p ∈ A ↔ p.1.card = K ∧ ∀ x ∈ p.1, (p.2 x).card = r x := by simp [A]
  split <;> rename_i h
  · obtain ⟨S,hS,hc⟩ := exists_subset_card_eq h
    have H x (hx : x ∈ S) : ∃ t : Finset D, t ⊆ univ ∧ t.card = r x :=
      exists_subset_card_eq (by simpa only [card_univ] using (mem_filter.mp (hS hx)).2)
    let k x := if hx : x ∈ S then (H x hx).choose else ∅
    have hk x (hx : x ∈ S) : (k x).card = r x := by simpa [k, hx] using (H x hx).choose_spec.2
    obtain ⟨p,hp,he⟩ := exists_mem_eq_inf A ⟨(S,k), (hm _).mpr ⟨hc,hk⟩⟩
      (fun p ↦ ((reached f p.1 p.2).card : WithTop ℕ))
    exact ⟨p.1,p.2, (hm p).mp hp |>.1, (hm p).mp hp |>.2, he⟩
  · have hA : A = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp ↦ by
      obtain ⟨hK,hk⟩ := (hm p).mp hp
      apply h; rw [← hK]; apply card_le_card; intro x hx
      exact mem_filter.mpr ⟨mem_univ _, (hk x hx) ▸ card_le_univ (p.2 x)⟩
    change A.inf _ = ⊤; simp [hA]

private lemma weight_union [DecidableEq Y] (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (P Q : Finset Y) :
    ∑ y ∈ P ∪ Q, w y ≤ (∑ y ∈ P, w y) + ∑ y ∈ Q, w y := by
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun y _ ↦ hw y)

private lemma weight_cover [DecidableEq Y] (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) (S : Finset X)
    (N : X → Finset Y) : ∑ y ∈ S.biUnion N, w y ≤ ∑ x ∈ S, ∑ y ∈ N x, w y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [biUnion_insert, sum_insert hx]; exact (weight_union w hw _ _).trans (by gcongr)

/-- **Weighted cost of local deletions.** Put a nonnegative weight on each right vertex.
After trimming, the loss of distinct-neighbor weight is at most the sum of the endpoint
weights of the deleted labels across the selected rows. Duplicate endpoints can make this
inequality strict. An endpoint that is still reached by another label is not lost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.32 and Proposition 5.33, pp. 154–155; the book counts untrimmed vertices
without weights. This deletion estimate is an extension. -/
theorem weighted_loss [Fintype D] [DecidableEq D] [DecidableEq Y] (f : X → D → Y)
    (S : Finset X) (k : X → Finset D) (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    (∑ y ∈ reached f S (fun _ ↦ univ), w y) ≤ (∑ y ∈ reached f S k, w y) +
      ∑ x ∈ S, ∑ d ∈ (k x)ᶜ, w (f x d) := by
  let del x := (k x)ᶜ
  have he : reached f S (fun _ ↦ univ) ⊆ reached f S k ∪ reached f S del := by
    intro y hy; obtain ⟨x,hx,h⟩ := mem_biUnion.mp hy; obtain ⟨d,_,rfl⟩ := mem_image.mp h
    by_cases hd : d ∈ k x
    · exact mem_union_left _ (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hd⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ (mem_compl.mpr hd)⟩)
  apply (sum_le_sum_of_subset_of_nonneg he (fun y _ _ ↦ hw y)).trans
  apply (weight_union w hw _ _).trans; apply add_le_add_right
  apply (weight_cover w hw S (fun x ↦ (del x).image (f x))).trans
  apply sum_le_sum; intro x _
  have hset : (del x).image (f x) = (del x).biUnion (fun d ↦ {f x d}) := by ext; simp [eq_comm]
  rw [hset]; simpa [del] using weight_cover w hw (del x) (fun d ↦ {f x d})

/-- **Transfer from ordinary expansion.** If each $K$-row set reaches at least $AK$ distinct
vertices before deletion, retaining $r$ labels per selected row leaves at least
$AK-K(D-r)$ vertices, with $D$ the number of labels. The factor $A$ may be nonintegral.
The estimate applies to every legal choice of retained labels, not an average over choices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.32, p. 154; the deletion-loss term for partial agreement is proved here, not
a conclusion stated in Proposition 5.33. -/
theorem expansion_transfer [Fintype D] [DecidableEq Y] (f : X → D → Y)
    {A : ℝ} {K r : ℕ} (h : ∀ S : Finset X, S.card = K → A*K ≤ (reached f S (fun _ ↦ univ)).card)
    (S : Finset X) (hS : S.card = K) (k : X → Finset D) (hk : ∀ x ∈ S, (k x).card = r) :
    A*K - K * ((Fintype.card D - r : ℕ) : ℝ) ≤ (reached f S k).card := by
  classical
  have H := weighted_loss f S k (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  simp only [sum_const, nsmul_eq_mul, mul_one, card_compl] at H
  have he : (∑ x ∈ S, ((Fintype.card D - (k x).card : ℕ) : ℝ)) =
      K * ((Fintype.card D-r : ℕ) : ℝ) := by
    calc
      _ = ∑ _x ∈ S, ((Fintype.card D - r : ℕ) : ℝ) := sum_congr rfl (fun x hx ↦ by rw [hk x hx])
      _ = _ := by simp [hS]
  rw [he] at H; linarith [h S hS]

/-- **Literal agreement fractions and the endpoint convention.**
For finite rows and a positive number $D$ of labels, strict agreement above a nonnegative
fraction $a<1$ requires $\lfloor aD\rfloor+1$ hits, not merely $\lceil aD\rceil$. At $a=1$ use
full agreement, equivalently quota $D$. Thus the partial-list criterion can be applied with the
book's strict comparison below one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Definition 5.28, p. 152, and §5.3, Proposition 5.33, pp. 154–155; here the probability
and endpoint cases are converted to integer quotas. -/
theorem fraction [Fintype X] [Fintype D] [Nonempty D] [DecidableEq Y] (f : X → D → Y)
    (T : Finset Y) (x : X) {a : ℝ} (ha : 0 ≤ a) :
    (x ∈ listed f (fun _ ↦ ⌊a * Fintype.card D⌋₊ + 1) T ↔
      a < (#{d | f x d ∈ T} : ℝ) / Fintype.card D) ∧
    (x ∈ listed f (fun _ ↦ Fintype.card D) T ↔ ∀ d, f x d ∈ T) := by
  simp only [listed, mem_filter, mem_univ, true_and]
  constructor
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), Nat.add_one_le_iff,
      Nat.floor_lt (mul_nonneg ha (Nat.cast_nonneg _))]
  · constructor
    · intro h d
      have he := eq_univ_of_card _ (le_antisymm (card_le_univ _) h)
      have hd := (Finset.ext_iff.mp he d).mpr (mem_univ d)
      exact (mem_filter.mp hd).2
    · intro h; simp [filter_true_of_mem (s := univ) (fun d _ ↦ h d)]

/-- **No labels need be retained at zero quota.**
For finite row, label and right vertex sets, with zero quota on every row the worst list has all
left vertices even for an empty target, and the minimum trimmed union is zero whenever $K$ rows
exist. In particular $K=0$ is not an exception to the inverse threshold law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.33, pp. 154–155; zero retained labels is a boundary case of this extension,
not the source's strict agreement above zero. -/
theorem zero_quota [Fintype X] [Fintype D] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (f : X → D → Y) (b K : ℕ) (hK : K ≤ Fintype.card X) :
    worst f (fun _ ↦ 0) b = Fintype.card X ∧ profile f (fun _ ↦ 0) K = 0 := by
  classical
  have hw c : worst f (fun _ ↦ 0) c = Fintype.card X := by
    apply le_antisymm (Finset.sup_le fun T _ ↦ card_le_univ _)
    have he : (listed f (fun _ ↦ 0) (∅ : Finset Y)).card = Fintype.card X := by simp [listed]
    rw [← he]; apply le_sup (f := fun T ↦ (listed f (fun _ ↦ 0) T).card)
    simp
  exact ⟨hw b, le_antisymm ((inverse_profile ..).mp ((hw 0).symm ▸ hK)) bot_le⟩

end MathlibExt.Combinatorics.SimpleGraph.TrimmedNeighborLists
