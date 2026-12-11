/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic

/-!
# Balancing probabilities speeds up coupon collection

A pair of coupon types can be pooled temporarily. Given the number of pooled draws, only
three cases matter: all of the first type, all of the second, or both. Convexity of powers
controls the monochromatic cases. Repeated two-coordinate transfers make all collectible
types equiprobable without altering the probability of null draws.
-/

noncomputable section
namespace ProbabilityTheory.CouponCollector
open MeasureTheory Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev addSeen (A S : Finset α) (i : α) := if i ∈ A then insert i S else S
private abbrev seen (A S : Finset α) {n : ℕ} (w : Fin n → α) := S ∪ (univ.image w ∩ A)
private abbrev fail (c : ℕ) (S : Finset α) : ℝ := if S.card < c then 1 else 0
private abbrev run (p : α → ℝ) (A S : Finset α) (n : ℕ) (F : Finset α → ℝ) :=
  ∑ w : Fin n → α, (∏ i, p (w i)) * F (seen A S w)

omit [Fintype α] in
private lemma seen_cons (A S : Finset α) (j : α) {n : ℕ} (w : Fin n → α) :
    seen A S (Fin.cons j w) = seen A (addSeen A S j) w := by
  have he : univ.image (Fin.cons j w) = insert j (univ.image w) := by
    ext x; simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, hi⟩; refine Fin.cases (fun h ↦ Or.inl h.symm) (fun k h ↦ Or.inr ⟨k, h⟩) i hi
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, Fin.cons_zero ..⟩
      · exact ⟨k.succ, Fin.cons_succ ..⟩
  by_cases hj : j ∈ A <;> ext x <;> simp only [seen, he, addSeen, hj, ite_true, ite_false,
    mem_union, mem_inter, mem_insert] <;> grind

private lemma step (p : α → ℝ) (A S : Finset α) (n : ℕ) (F : Finset α → ℝ) :
    run p A S (n + 1) F = ∑ i, p i * run p A (addSeen A S i) n F := by
  unfold run; rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro j _; rw [mul_sum]; apply sum_congr rfl; intro w _
  change (∏ i : Fin (n + 1), p ((Fin.cons j w : Fin (n + 1) → α) i)) *
    F (seen A S (Fin.cons j w)) = _
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, seen_cons, mul_assoc]

private abbrev block (p : α → ℝ) (x y : α) (c k : ℕ) (S : Finset α) : ℝ :=
  if k = 0 then fail c S else
    let B := fail c (insert x (insert y S))
    (p x + p y) ^ k * B + (p x) ^ k * (fail c (insert x S) - B) +
      (p y) ^ k * (fail c (insert y S) - B)

omit [Fintype α] in
private lemma block_succ (p : α → ℝ) (x y : α) (c k : ℕ) (S : Finset α) :
    block p x y c (k + 1) S = p x * block p x y c k (insert x S) +
      p y * block p x y c k (insert y S) := by
  cases k <;> simp only [block, ite_true, Nat.succ_ne_zero, ite_false, insert_comm y x,
    insert_idem, pow_succ] <;> ring

private lemma pool (p : α → ℝ) (A S : Finset α) (x y : α) (hxy : x ≠ y) (hx : x ∈ A)
    (hy : y ∈ A) (c k n : ℕ) :
    run p A S (n + 1) (block p x y c k) =
      (∑ j ∈ (univ.erase x).erase y, p j * run p A (addSeen A S j) n (block p x y c k)) +
      run p A S n (block p x y c (k + 1)) := by
  rw [step]; let f j := p j * run p A (addSeen A S j) n (block p x y c k)
  rw [← sum_erase_add univ f (mem_univ x),
    ← sum_erase_add (univ.erase x) f (by simp [hxy.symm] : y ∈ univ.erase x), add_assoc]
  congr 1
  dsimp only [f, run, addSeen]; simp only [hx, hy, ite_true, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro w _
  simp only [seen, insert_union, block_succ p x y c k]; ring

private lemma reduce_pair (p q : α → ℝ) (A : Finset α) (x y : α) (hxy : x ≠ y) (hx : x ∈ A)
    (hy : y ∈ A) (hp : ∀ i, 0 ≤ p i) (hother : ∀ j, j ≠ x → j ≠ y → q j = p j)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hqx : q x = u * p x + (1 - u) * p y)
    (hqy : q y = (1 - u) * p x + u * p y) (c n k : ℕ) (S : Finset α) (hsx : x ∉ S) (hsy : y ∉ S) :
    run q A S n (block q x y c k) ≤ run p A S n (block p x y c k) := by
  induction n generalizing k S with
  | zero =>
    simp only [run, Fintype.sum_unique, Fin.prod_univ_zero, one_mul]
    simp only [seen, univ_eq_empty, image_empty, empty_subset, inf_of_le_left, sup_of_le_left]
    by_cases hk : k = 0
    · simp [block, hk]
    simp only [block, hk, ite_false]
    have H := (convexOn_pow (𝕜 := ℝ) k).2 (x := p x) (y := p y) (hp x) (hp y)
      hu (sub_nonneg.2 hu') (by ring)
    have H' := (convexOn_pow (𝕜 := ℝ) k).2 (x := p x) (y := p y) (hp x) (hp y)
      (sub_nonneg.2 hu') hu (by ring)
    simp only [smul_eq_mul] at H H'
    have pow_le : q x ^ k + q y ^ k ≤ p x ^ k + p y ^ k := by rw [hqx, hqy]; linarith
    have eq : q x + q y = p x + p y := by rw [hqx, hqy]; ring
    have hsingle : fail c (insert x S) = fail c (insert y S) := by simp [fail, hsx, hsy]
    have nonneg : 0 ≤ fail c (insert y S) - fail c (insert x (insert y S)) := by
      simp only [fail]; split <;> split <;> norm_num
      rename_i h₁ h₂; exact (h₁ ((Finset.card_le_card (subset_insert ..)).trans_lt h₂)).elim
    rw [eq, hsingle]; linarith [mul_le_mul_of_nonneg_right pow_le nonneg]
  | succ n ih =>
    rw [pool q A S x y hxy hx hy, pool p A S x y hxy hx hy]
    apply add_le_add _ (ih (k + 1) S hsx hsy); apply sum_le_sum; intro j hj
    obtain ⟨hjy, hjx, _⟩ := by simpa only [mem_erase] using hj
    rw [hother j hjx hjy]; apply mul_le_mul_of_nonneg_left _ (hp j)
    apply ih <;> by_cases hj : j ∈ A <;> simp_all [addSeen, Ne.symm]

private lemma balance (p q : α → ℝ) (A : Finset α) (x y : α) (hxy : x ≠ y) (hx : x ∈ A)
    (hy : y ∈ A) (hp : ∀ i, 0 ≤ p i) (hother : ∀ j, j ≠ x → j ≠ y → q j = p j)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hqx : q x = u * p x + (1 - u) * p y)
    (hqy : q y = (1 - u) * p x + u * p y) (c n : ℕ) :
    run q A ∅ n (fail c) ≤ run p A ∅ n (fail c) := by
  have e (f : α → ℝ) : block f x y c 0 = fail c := by funext S; simp [block]
  simpa only [e] using reduce_pair p q A x y hxy hx hy hp hother hu hu' hqx hqy c n 0 ∅
    (by simp) (by simp)

private abbrev tailWeight (A : Finset α) (c n : ℕ) (p : α → ℝ) := run p A ∅ n (fail c)
private abbrev upd (p : α → ℝ) (x y : α) (v w : ℝ) := Function.update (Function.update p y w) x v

omit [Fintype α] [DecidableEq α] in
private lemma sum_pair (A : Finset α) {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (p q : α → ℝ) (ho : ∀ j, j ≠ x → j ≠ y → q j = p j) :
    (∑ j ∈ A, q j) - (∑ j ∈ A, p j) = (q x + q y) - (p x + p y) := by
  classical
  have hya : y ∈ A.erase x := mem_erase.2 ⟨hxy.symm, hy⟩
  rw [← sum_erase_add A q hx, ← sum_erase_add A p hx, ← sum_erase_add _ q hya,
    ← sum_erase_add _ p hya]
  have he : ∑ j ∈ (A.erase x).erase y, q j = ∑ j ∈ (A.erase x).erase y, p j :=
    sum_congr rfl fun j hj ↦ ho j (mem_erase.1 (mem_erase.1 hj).2).1 (mem_erase.1 hj).1
  rw [he]; ring

-- A transfer may be specified by the desired new coordinate, without a mixing parameter.
private lemma inward (A : Finset α) (c n : ℕ) (p q : α → ℝ) (x y : α) (hx : x ∈ A)
    (hy : y ∈ A) (hxy : x ≠ y) (hp : ∀ i, 0 ≤ p i) (ho : ∀ j, j ≠ x → j ≠ y → q j = p j)
    (hlt : p x < p y) (hlo : p x ≤ q x) (hhi : q x ≤ p y) (hs : q x + q y = p x + p y) :
    tailWeight A c n q ≤ tailWeight A c n p := by
  let u := (p y - q x) / (p y - p x)
  have hpos := sub_pos.2 hlt
  apply balance p q A x y hxy hx hy hp ho (u := u)
  · exact div_nonneg (sub_nonneg.2 hhi) hpos.le
  · apply (div_le_one hpos).2; linarith
  · dsimp [u]; field_simp; ring
  · dsimp [u]; field_simp; linear_combination (p y - p x) * hs

private lemma uniform_min (A : Finset α) (c n : ℕ) (q : α → ℝ) (v : ℝ) (hq : ∀ j ∈ A, q j = v)
    (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (ho : ∀ i ∉ A, p i = q i)
    (hs : ∑ i ∈ A, p i = ∑ i ∈ A, q i) : tailWeight A c n q ≤ tailWeight A c n p := by
  classical
  let bad (f : α → ℝ) := A.filter fun i ↦ f i ≠ q i
  induction h : (bad p).card using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases he : p = q
    · rw [he]
    have hlow : ∃ x ∈ A, p x < q x := by
      by_contra! hc
      have diff : ∃ i ∈ A, q i < p i := by
        by_contra! hn; apply he; funext i
        by_cases hi : i ∈ A
        · exact le_antisymm (hn i hi) (hc i hi)
        · exact ho i hi
      exact (sum_lt_sum hc diff).ne hs.symm
    obtain ⟨x, hx, hpx⟩ := hlow
    have hhigh : ∃ y ∈ A, q y < p y := by
      by_contra! hc; exact (sum_lt_sum hc ⟨x, hx, hpx⟩).ne hs
    obtain ⟨y, hy, hpy⟩ := hhigh
    rw [hq x hx] at hpx; rw [hq y hy] at hpy
    have hxy : x ≠ y := fun h ↦ by subst y; linarith
    let f := upd p x y v (p x + p y - v)
    have fx : f x = v := by simp [f, upd]
    have fy : f y = p x + p y - v := by simp [f, upd, hxy.symm]
    have fo (j) (hj : j ≠ x) (hj' : j ≠ y) : f j = p j := by simp [f, upd, hj, hj']
    have fs : f x + f y = p x + p y := by rw [fx, fy]; ring
    have hfa : ∑ i ∈ A, f i = ∑ i ∈ A, q i := by linarith [sum_pair A hx hy hxy p f fo]
    have hf (i) : 0 ≤ f i := by
      by_cases hix : i = x
      · subst i; rw [fx]; exact (hp x).trans hpx.le
      by_cases hiy : i = y
      · subst i; rw [fy]; linarith [hp x]
      · rw [fo i hix hiy]; exact hp i
    have ht : bad f ⊆ bad p := by
      intro i hi; obtain ⟨hi, hne⟩ := mem_filter.1 hi; refine mem_filter.2 ⟨hi, ?_⟩
      by_cases hix : i = x
      · subst i; exact (hne (fx.trans (hq x hx).symm)).elim
      by_cases hiy : i = y
      · subst i; rw [hq y hy]; exact hpy.ne'
      · simpa only [fo i hix hiy] using hne
    have hlt : (bad f).card < m := by
      rw [← h]; apply card_lt_card ((ssubset_iff_of_subset ht).2 ?_)
      exact ⟨x, mem_filter.2 ⟨hx, (hq x hx).symm ▸ hpx.ne⟩, by simp [bad, fx, hq x hx]⟩
    refine (ih _ hlt f hf (fun i hi ↦ ?_) hfa rfl).trans
      (inward A c n p f x y hx hy hxy hp fo (hpx.trans hpy) (fx ▸ hpx.le) (fx ▸ hpy.le) fs)
    exact (fo i (fun e ↦ hi (e ▸ hx)) (fun e ↦ hi (e ▸ hy))).trans (ho i hi)

private lemma concentrated_max (A : Finset α) (c n : ℕ) (q : α → ℝ) (v : ℝ) (z : α)
    (hz : z ∈ A) (hq : ∀ j ∈ A, j ≠ z → q j = v) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hv : 0 ≤ v) (hl : ∀ i ∈ A, v ≤ p i) (ho : ∀ i ∉ A, p i = q i)
    (hs : ∑ i ∈ A, p i = ∑ i ∈ A, q i) : tailWeight A c n p ≤ tailWeight A c n q := by
  classical
  let bad (f : α → ℝ) := (A.erase z).filter fun i ↦ v < f i
  induction h : (bad p).card using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    by_cases he : (bad p).Nonempty
    · obtain ⟨x, hx⟩ := he; obtain ⟨hmem, hlt⟩ := mem_filter.1 hx
      obtain ⟨hxz, hxA⟩ := mem_erase.1 hmem
      let f := upd p x z v (p x + p z - v)
      have fx : f x = v := by simp [f, upd]
      have fz : f z = p x + p z - v := by simp [f, upd, hxz.symm]
      have fo (i) (hix : i ≠ x) (hiz : i ≠ z) : f i = p i := by simp [f, upd, hix, hiz]
      have fs : f x + f z = p x + p z := by rw [fx, fz]; ring
      have ht : bad f ⊆ bad p := by
        intro i hi; obtain ⟨hm, hh⟩ := mem_filter.1 hi
        by_cases hix : i = x
        · subst i; rw [fx] at hh; exact hh.false.elim
        · exact mem_filter.2 ⟨hm, (fo i hix (mem_erase.1 hm).1) ▸ hh⟩
      have hb : (bad f).card < m := by rw [← h]; exact card_lt_card ((ssubset_iff_of_subset ht).2
        ⟨x, hx, by simp [bad, fx]⟩)
      have fle (i : α) (hi : i ∈ A) : v ≤ f i := by
        by_cases hix : i = x
        · subst i; rw [fx]
        by_cases hiz : i = z
        · subst i; rw [fz]; linarith [hl z hz]
        · rw [fo i hix hiz]; exact hl i hi
      have hfo (i) (hi : i ∉ A) : f i = p i := fo i (fun e ↦ hi (e ▸ hxA)) (fun e ↦ hi (e ▸ hz))
      have fp (i) : 0 ≤ f i := by
        by_cases hi : i ∈ A
        · exact hv.trans (fle i hi)
        · exact hfo i hi ▸ hp i
      refine (inward A c n f p x z hxA hz hxz fp (fun i h₁ h₂ ↦ (fo i h₁ h₂).symm)
        (by rw [fx, fz]; linarith [hl z hz]) (fx ▸ hlt.le)
        (by rw [fz]; linarith [hl z hz]) fs.symm).trans ?_
      exact ih _ hb f fp fle (fun i hi ↦ (hfo i hi).trans (ho i hi))
        (by linarith [sum_pair A hxA hz hxz p f fo]) rfl
    · have H (i) (hi : i ∈ A.erase z) : p i = q i := by
        rw [hq i (mem_erase.1 hi).2 (mem_erase.1 hi).1]
        apply le_antisymm _ (hl i (mem_erase.1 hi).2)
        exact le_of_not_gt fun h ↦ he ⟨i, mem_filter.2 ⟨hi, h⟩⟩
      have hsum := sum_congr rfl H
      have hz' : p z = q z := by linarith [sum_erase_add A p hz, sum_erase_add A q hz]
      have eq : p = q := by
        funext i; by_cases hia : i ∈ A
        · by_cases hiz : i = z
          · exact hiz ▸ hz'
          · exact H i (mem_erase.2 ⟨hiz, hia⟩)
        · exact ho i hia
      rw [eq]

private abbrev mass [MeasurableSpace α] (p : Measure α) (i : α) := p.real {i}

/-- **Tail probability for partial coupon collection.**
After $n$ independent draws from $p$ on a finite alphabet, this is the probability that
fewer than $c$ distinct types in the collectible set $A$ have occurred. Types outside $A$
consume draws but do not count toward the target.

Source: E. Anceaume, Y. Busnel, E. Schulte-Geers and B. Sericola, *Optimization results for
a generalized coupon collector problem*, [§§2.1–2.2, pp. 3 and 7](https://arxiv.org/pdf/1504.03878#page=3),
identify the collection-time tail with the event of too few distinct types, with one null
type in §2.2. Here any number of types may be ignored. -/
@[expose] public noncomputable def partialCollectionTail [MeasurableSpace α] (p : Measure α)
    (A : Finset α) (c n : ℕ) : ℝ :=
  (Measure.pi (fun _ : Fin n ↦ p)).real {w | (univ.image w ∩ A).card < c}

private lemma tail_eq_weight [MeasurableSpace α] [MeasurableSingletonClass α] (p : Measure α)
    [IsProbabilityMeasure p] (A : Finset α) (c n : ℕ) :
    partialCollectionTail p A c n = tailWeight A c n (mass p) := by
  classical
  let E := (univ : Finset (Fin n → α)).filter (fun w ↦ (univ.image w ∩ A).card < c)
  have hE : {w : Fin n → α | (univ.image w ∩ A).card < c} = ↑E := by ext; simp [E]
  rw [partialCollectionTail, hE, ← sum_measureReal_singleton]; unfold E; rw [Finset.sum_filter]
  unfold tailWeight run; apply sum_congr rfl; intro w _
  by_cases h : (univ.image w ∩ A).card < c <;>
    simp [h, mass, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, seen, fail]

private lemma ignore_null (p q : α → ℝ) (A : Finset α) (ha : ∀ i ∈ A, p i = q i)
    (hnull : ∑ i ∈ Aᶜ, p i = ∑ i ∈ Aᶜ, q i) (c n : ℕ) (S : Finset α) :
    run p A S n (fail c) = run q A S n (fail c) := by
  classical
  induction n generalizing S with
  | zero => simp [run]
  | succ n ih =>
    rw [step, step]; simp_rw [ih]
    rw [← sum_add_sum_compl A, ← sum_add_sum_compl A (fun j ↦ q j * _)]
    congr 1
    · exact sum_congr rfl (fun i hi ↦ by rw [ha i hi])
    · have H (j : α) (hj : j ∈ Aᶜ) : addSeen A S j = S := by simp [addSeen, mem_compl.1 hj]
      rw [sum_congr rfl (fun j hj ↦ congrArg (fun T ↦ p j * run q A T n (fail c)) (H j hj)),
        sum_congr rfl (fun j hj ↦ congrArg (fun T ↦ q j * run q A T n (fail c)) (H j hj)),
        ← sum_mul, ← sum_mul, hnull]

variable [MeasurableSpace α] [MeasurableSingletonClass α]
-- When the mass on the collectible set is fixed, copy the old weights off that set.
private abbrev splice (p q : Measure α) (A : Finset α) (i : α) :=
  if i ∈ A then mass q i else mass p i

private lemma splice_facts (p q : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    (A : Finset α) (hs : p.real (A : Set α) = q.real (A : Set α)) (c n : ℕ) :
    tailWeight A c n (mass q) = tailWeight A c n (splice p q A) ∧
    ∑ i ∈ A, mass p i = ∑ i ∈ A, splice p q A i := by
  have h₁ (i) (hi : i ∈ Aᶜ) : splice p q A i = mass p i := ite_eq_right (mem_compl.1 hi)
  have h₂ (i) (hi : i ∈ A) : splice p q A i = mass q i := ite_eq_left hi
  constructor
  · apply ignore_null _ _ A (fun i hi ↦ (h₂ i hi).symm)
    rw [sum_congr rfl h₁]
    simp only [mass, sum_measureReal_singleton, Finset.coe_compl, measureReal_compl A.measurableSet,
      probReal_univ, hs]
  · rw [sum_congr rfl h₂]; simpa only [mass, sum_measureReal_singleton] using hs

omit [Fintype α] in
/-- **Mixing two coupon probabilities shortens collection in stochastic order.**
Choose two distinct collectible types and mix their probabilities using the same mixing
weight $u\in[0,1]$ in opposite orders, leaving the other probabilities unchanged. For every
target $c$ and horizon $n$, the probability that fewer than $c$ collectible types have
appeared by draw $n$ cannot increase.

Source: E. Anceaume, Y. Busnel, E. Schulte-Geers and B. Sericola, *Optimization results for
a generalized coupon collector problem*, [§2.1, Theorem 1, p. 3](https://arxiv.org/pdf/1504.03878#page=3),
for positive probabilities and no null type. The formulation allowing zero masses and an
arbitrary ignored set is proved here. -/
public theorem partialCollectionTail_pair_mix [Finite α] (p q : Measure α) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (A : Finset α) {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    {u : ℝ} (hu : u ∈ Set.Icc 0 1) (ho : ∀ j, j ≠ x → j ≠ y → q.real {j} = p.real {j})
    (hx' : q.real {x} = u * p.real {x} + (1 - u) * p.real {y})
    (hy' : q.real {y} = (1 - u) * p.real {x} + u * p.real {y}) (c n : ℕ) :
    partialCollectionTail q A c n ≤ partialCollectionTail p A c n := by
  let := Fintype.ofFinite α
  rw [tail_eq_weight, tail_eq_weight]
  exact balance _ _ A x y hxy hx hy (fun _ ↦ measureReal_nonneg) ho hu.1 hu.2 hx' hy' c n

omit [Fintype α] in
/-- **Equal collectible probabilities minimize the collection-time tail.**
Fix the total probability assigned to the collectible set. Giving its types equal masses
minimizes, at every horizon $n$, the probability of not yet having collected $c$ distinct
types. Only the total ignored mass matters; it need not be distributed in the same way.

Source: E. Anceaume, Y. Busnel, E. Schulte-Geers and B. Sericola, *Optimization results for
a generalized coupon collector problem*, [§2, Theorems 2–3, pp. 5–7](https://arxiv.org/pdf/1504.03878#page=7),
for positive coupon masses, with or without a null coupon. The boundary cases and multiple
ignored types are included here. -/
public theorem partialCollectionTail_uniform_min [Finite α] (p q : Measure α)
    [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (A : Finset α) (hs : p.real (A : Set α) = q.real (A : Set α))
    {v : ℝ} (hv : ∀ j ∈ A, q.real {j} = v) (c n : ℕ) :
    partialCollectionTail q A c n ≤ partialCollectionTail p A c n := by
  let := Fintype.ofFinite α
  obtain ⟨he, hsum⟩ := splice_facts p q A hs c n
  rw [tail_eq_weight, tail_eq_weight, he]
  exact uniform_min A c n _ v (fun i hi ↦ by simpa [splice, hi] using hv i hi) _
    (fun _ ↦ measureReal_nonneg) (fun i hi ↦ by simp [splice, hi]) hsum

omit [Fintype α] in
/-- **Concentrating the surplus maximizes the collection-time tail.**
Suppose each collectible type has probability at least $v\ge0$. With fixed total collectible
mass, the probability of having fewer than $c$ collectible types after $n$ draws is maximized
by leaving all but one collectible probability at $v$ and assigning the surplus to that one
chosen type. This holds for every choice of the recipient and every $c,n$.

Source: E. Anceaume, Y. Busnel, E. Schulte-Geers and B. Sericola, *Optimization results for
a generalized coupon collector problem*, [§3, Theorem 4, p. 8](https://arxiv.org/pdf/1504.03878#page=8),
for a positive lower bound and one null type. A zero lower bound and multiple ignored types
are allowed here. -/
public theorem partialCollectionTail_concentrated_max [Finite α] (p q : Measure α)
    [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (A : Finset α) (hs : p.real (A : Set α) = q.real (A : Set α))
    {z : α} (hz : z ∈ A) {v : ℝ} (hv : 0 ≤ v) (hl : ∀ i ∈ A, v ≤ p.real {i})
    (hq : ∀ i ∈ A, i ≠ z → q.real {i} = v) (c n : ℕ) :
    partialCollectionTail p A c n ≤ partialCollectionTail q A c n := by
  let := Fintype.ofFinite α
  obtain ⟨he, hsum⟩ := splice_facts p q A hs c n
  rw [tail_eq_weight, tail_eq_weight, he]
  exact concentrated_max A c n _ v z hz (fun i hi hiz ↦ by simpa [splice, hi] using hq i hi hiz) _
    (fun _ ↦ measureReal_nonneg) hv hl (fun i hi ↦ by simp [splice, hi]) hsum

end ProbabilityTheory.CouponCollector
