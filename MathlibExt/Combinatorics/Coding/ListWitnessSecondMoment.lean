/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Second moment of large-list witnesses for uniform independent encoding tables

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(1)–(3), pp. 157–158 asks for a mean lower bound
and a variance upper bound for random-code list witnesses. Here finite labeled tables yield
exact moments in terms of ball intersections, without an asymptotic intersection estimate.
-/

public section

namespace MathlibExt.Combinatorics.Coding.ListWitnessSecondMoment

open Finset

variable {A : Type*} [Fintype A] [DecidableEq A] {n M : ℕ}

private abbrev Word (n : ℕ) (A : Type*) := Fin n → A
private abbrev Book (M n : ℕ) (A : Type*) := Fin M → Word n A
private def sets (M s : ℕ) := (univ : Finset (Fin M)).powersetCard s
private def index (A : Type*) [Fintype A] (n M s : ℕ) := (univ : Finset (Word n A)) ×ˢ sets M s

/-- **One list witness.** For a finite alphabet, a center $y$ of length $n$, a natural radius
$e$, and a set $S$ of message labels among $M$, take all encoding tables sending every label
in $S$ into the closed Hamming ball about $y$. Labels outside $S$ are unrestricted.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(1), pp. 157–158 (witness event). -/
def event (e : ℕ) (y : Fin n → A) (S : Finset (Fin M)) :=
  Fintype.piFinset fun i ↦ if i ∈ S then Hamming.ball y e else univ

/-- **Number of oversized-list witnesses of a specified size.** For a labeled encoding table
$C$ with $M$ messages and length $n$ over a finite alphabet, count pairs $(y,S)$ with $|S|=s$
whose labels all map within distance $e$ of $y$. Here $e,s$ are natural; take $s=L+1$ to
detect a list exceeding $L$. No injectivity condition is imposed on the table.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(1), pp. 157–158 (message-level count). -/
def witnesses (e s : ℕ) (C : Fin M → Fin n → A) :=
  ((index A n M s).filter fun p ↦ C ∈ event e p.1 p.2).card

private theorem mem_event (e : ℕ) (C : Book M n A) (y : Word n A) (S : Finset (Fin M)) :
    C ∈ event e y S ↔ ∀ i ∈ S, hammingDist y (C i) ≤ e := by
  rw [event, Fintype.mem_piFinset]
  constructor
  · intro h i hi; simpa [hi] using h i
  · intro h i; by_cases hi : i ∈ S <;> simp [hi, h]

/-- **Zero witnesses characterize list decoding.** For any length-$n$ encoding table with $M$
labels over a finite alphabet and any natural radius $e$, the witness count at size $L+1$
vanishes exactly when each received center has at most $L$ labels in its closed radius-$e$ ball.
Two labels with identical outputs still count twice in the list.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(1), pp. 157–158 (zero criterion). -/
theorem witnesses_zero_iff (e L : ℕ) (C : Fin M → Fin n → A) :
    witnesses e (L + 1) C = 0 ↔ ∀ y, (univ.filter fun i ↦ hammingDist y (C i) ≤ e).card ≤ L := by
  rw [witnesses, card_filter_eq_zero_iff]
  constructor
  · intro h y; by_contra! hl
    obtain ⟨S, hS, hc⟩ := exists_subset_card_eq hl
    exact h (y, S) (mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, hc⟩⟩)
      ((mem_event ..).mpr fun i hi ↦ (mem_filter.mp (hS hi)).2)
  · rintro h ⟨y,S⟩ hS hE
    have hsub : S ⊆ univ.filter (fun i ↦ hammingDist y (C i) ≤ e) := fun i hi ↦
      mem_filter.mpr ⟨mem_univ _, (mem_event ..).mp hE i hi⟩
    have := (card_le_card hsub).trans (h y)
    have hc : S.card = L + 1 := (mem_powersetCard.mp (mem_product.mp hS).2).2
    omega

/-- **Normalized Hamming-ball volume.**
For natural $q,n,e$ put $V=\sum_{i=0}^e\binom ni\max\{q-1,0\}^i$. The normalized volume is
$V/q^n$ in the reals, with division by zero totalized to zero. For $q>0$ it is the probability
that a uniform word of length $n$ has at most $e$ disagreements with a fixed word.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(2), p. 158 (one-word probability). -/
noncomputable def density (q n e : ℕ) : ℝ :=
  ((∑ i ∈ range (e + 1), n.choose i * (q - 1) ^ i : ℕ) : ℝ) / (q : ℝ) ^ n

omit [DecidableEq A] in
private theorem cyl (f : Fin M → Finset (Word n A)) :
    ((Fintype.piFinset f).card : ℝ) / Fintype.card (Book M n A) =
      ∏ i, ((f i).card : ℝ) / (Fintype.card A : ℝ) ^ n := by
  rw [Fintype.card_piFinset, Fintype.card_pi_const, Fintype.card_pi_const]
  simp [prod_div_distrib]

/-- **Joint probability for two witness events.**
Choose $M$ labeled words of length $n$ independently and uniformly over a finite nonempty
alphabet with decidable equality. Fix two centers and two label sets of the same size $s$,
sharing $j$ labels. Let $\mu$ be the fraction of words in one closed radius-$e$ ball and $b$
the fraction in the intersection of the two balls. The probability that all labels in each set
land in its specified ball is $\mu^{2\max\{s-j,0\}}b^j$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(3), p. 158 suggests analyzing two witness
events by their common labels. The exact finite probability for two balls with shared-label
count $j$ is derived here. -/
theorem joint_fraction [Nonempty A] (e : ℕ) (y z : Fin n → A) (S T : Finset (Fin M))
    (hst : S.card = T.card) :
    (((event e y S ∩ event e z T).card : ℕ) : ℝ) / Fintype.card (Fin M → Fin n → A) =
      density (Fintype.card A) n e ^ (2 * (S.card - (S ∩ T).card)) *
        (((Hamming.ball y e ∩ Hamming.ball z e).card : ℝ) / (Fintype.card A : ℝ) ^ n) ^
          (S ∩ T).card := by
  let A₁ i := if i ∈ S then Hamming.ball y e else univ
  let A₂ i := if i ∈ T then Hamming.ball z e else univ
  have he : event e y S ∩ event e z T = Fintype.piFinset (fun i ↦ A₁ i ∩ A₂ i) := by
    ext C; simp [event, Fintype.mem_piFinset, A₁, A₂, forall_and]
  let μ := density (Fintype.card A) n e
  let b := ((Hamming.ball y e ∩ Hamming.ball z e).card : ℝ) / (Fintype.card A : ℝ) ^ n
  have hf (i : Fin M) : ((A₁ i ∩ A₂ i).card : ℝ) / (Fintype.card A : ℝ) ^ n =
      (if i ∈ S \ T then μ else 1) * (if i ∈ T \ S then μ else 1) *
        (if i ∈ S ∩ T then b else 1) := by
    by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;>
      simp [A₁, A₂, μ, b, density, hS, hT, Fintype.card_ne_zero]
  rw [he, cyl]; simp_rw [hf, prod_mul_distrib, prod_ite_mem]
  simp only [univ_inter, prod_const, card_sdiff, inter_comm T S, ← hst, ← pow_add, two_mul, μ, b]

private theorem single_fraction [Nonempty A] (e : ℕ) (y : Word n A) (S : Finset (Fin M)) :
    ((event e y S).card : ℝ) / Fintype.card (Book M n A) =
      density (Fintype.card A) n e ^ S.card := by
  simpa [density] using joint_fraction e y y S S rfl

private theorem ind_mean {B : Type*} [Fintype B] [DecidableEq B] (U : Finset B) :
    univ.expect (fun x : B ↦ if x ∈ U then (1 : ℝ) else 0) = (U.card : ℝ) / Fintype.card B := by
  rw [expect_eq_sum_div_card, sum_boole]; simp

private def hit (e : ℕ) (p : Word n A × Finset (Fin M)) (C : Book M n A) : ℝ :=
  if C ∈ event e p.1 p.2 then 1 else 0

private theorem expand_count (e s : ℕ) (C : Book M n A) :
    (witnesses e s C : ℝ) = ∑ u ∈ index A n M s, hit e u C := (sum_boole _ _).symm

/-- **Exact mean witness count.** With $M$ labeled words sampled independently and uniformly
from $q^n$ words over a nonempty finite alphabet, the expected number of radius-$e$ witnesses
of size $s$ equals $q^n\binom Ms\mu^s$, where $\mu$ is the normalized closed-ball volume.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(2), p. 158 asks for a lower bound on the mean.
Here the exact expectation for $M$ iid labeled outputs and witness size $s$ is
$q^n\binom{M}{s}\mu^s$. -/
theorem witness_mean (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (M n e s : ℕ) :
    univ.expect (fun C : Fin M → Fin n → A ↦ (witnesses e s C : ℝ)) =
      (Fintype.card A : ℝ) ^ n * M.choose s * density (Fintype.card A) n e ^ s := by
  simp_rw [expand_count, expect_sum_comm]
  have step (u : Word n A × Finset (Fin M)) (hu : u ∈ index A n M s) :
      univ.expect (hit e u) = density (Fintype.card A) n e ^ s := by
    change univ.expect (fun C ↦ if C ∈ event e u.1 u.2 then (1 : ℝ) else 0) = _
    rw [ind_mean, single_fraction, (mem_powersetCard.mp (mem_product.mp hu).2).2]
  rw [sum_congr rfl step]; simp [index, sets, mul_assoc]

private theorem overlap_count (S : Finset (Fin M)) {s j : ℕ} (hS : S.card = s) (hj : j ≤ s) :
    ((sets M s).filter fun T ↦ (S ∩ T).card = j).card = s.choose j * (M - s).choose (s - j) := by
  let B := ((S.powersetCard j) ×ˢ (Sᶜ.powersetCard (s - j)))
  have hcard : B.card = _ := card_product ..
  have eq : ((sets M s).filter fun T ↦ (S ∩ T).card = j).card = B.card := by
    apply card_bij fun T _ ↦ (S ∩ T, T \ S)
    · intro T hT
      obtain ⟨ht, hc⟩ := mem_filter.mp hT
      refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_left, hc⟩,
        mem_powersetCard.mpr ⟨?_, ?_⟩⟩
      · exact fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2
      · rw [card_sdiff, hc, (mem_powersetCard.mp ht).2]
    · intro T _ U _ h
      have hl := congrArg Prod.fst h; have hr := congrArg Prod.snd h
      change S ∩ T = S ∩ U at hl; change T \ S = U \ S at hr
      calc T = T \ S ∪ S ∩ T := by rw [inter_comm, sdiff_union_inter]
           _ = U \ S ∪ S ∩ U := by rw [hl, hr]
           _ = U := by rw [inter_comm, sdiff_union_inter]
    · rintro ⟨X,Y⟩ hxy
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      obtain ⟨hxS,hx⟩ := mem_powersetCard.mp hx
      obtain ⟨hyS,hy⟩ := mem_powersetCard.mp hy
      have hd : Disjoint X Y := disjoint_left.mpr fun _ hX hY ↦ (mem_compl.mp (hyS hY)) (hxS hX)
      have h1 : S ∩ (X ∪ Y) = X := by
        ext i; simp only [mem_inter, mem_union]
        have a : i ∈ X → i ∈ S := fun h ↦ hxS h
        have b : i ∈ Y → i ∉ S := fun h ↦ mem_compl.mp (hyS h)
        tauto
      have h2 : (X ∪ Y) \ S = Y := by
        ext i; simp only [mem_sdiff, mem_union]
        have a : i ∈ X → i ∈ S := fun h ↦ hxS h
        have b : i ∈ Y → i ∉ S := fun h ↦ mem_compl.mp (hyS h)
        tauto
      refine ⟨X ∪ Y, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩, Prod.ext h1 h2⟩
      · rw [card_union_of_disjoint hd, hx, hy]; omega
      · rw [h1]; exact hx
  rw [eq, hcard]; simp [card_compl, hS]

private theorem strata (S : Finset (Fin M)) {s : ℕ} (hS : S.card = s) (f : ℕ → ℝ) :
    ∑ T ∈ sets M s, f (S ∩ T).card =
      ∑ j ∈ range (s + 1), (s.choose j * (M - s).choose (s - j) : ℕ) * f j := by
  have maps (T : Finset (Fin M)) (_ : T ∈ sets M s) : (S ∩ T).card ∈ range (s + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq hS))
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [sum_congr rfl (fun T ht ↦ congrArg f (mem_filter.mp ht).2), sum_const, nsmul_eq_mul,
    overlap_count S hS (Nat.lt_succ_iff.mp (mem_range.mp hj))]

/-- **Sum over witness overlaps.**
For a finite alphabet with $q$ symbols and decidable equality, consider $M$ labeled words of
length $n$, radius $e$ and subset size $s$. Sum over ordered centers $y,z$ and $0\le j\le s$.
With $a=\max\{s-j,0\}$, $h=\max\{M-s,0\}$, the summand is $\binom Ms\binom sj\binom
ha\mu^{2a}b_{yz}^j$. Here $\mu$ is the closed-ball volume divided by $q^n$, and $b_{yz}$ is
the size of the intersection of the two closed balls divided by $q^n$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(3), p. 158 proposes a variance bound and hints
at counting overlaps. This weighted sum with exact subset multiplicities and two-ball
intersection volumes is defined here. -/
noncomputable def overlapMoment (A : Type*) [Fintype A] [DecidableEq A] (M n e s : ℕ) : ℝ :=
  let q := Fintype.card A
  let μ := density q n e
  M.choose s * ∑ y : Fin n → A, ∑ z : Fin n → A, ∑ j ∈ range (s + 1),
    (s.choose j * (M - s).choose (s - j) : ℕ) * (μ ^ (2 * (s - j)) *
      (((Hamming.ball y e ∩ Hamming.ball z e).card : ℝ) / (q : ℝ) ^ n) ^ j)

/-- **Second moment of oversized-list witnesses.**
Let $M$ labels receive independent uniform words of length $n$ on a finite nonempty alphabet
with decidable equality. Count pairs of a center and an $s$-element label set whose outputs
all lie in its closed radius-$e$ ball. The expected square of this count is the sum over
ordered centers $y,z$ and $0\le j\le s$ of $\binom Ms\binom sj\binom{h}{a}\mu^{2a}b_{yz}^j$,
where $a=\max\{s-j,0\}$ and $h=\max\{M-s,0\}$. The one-ball fraction is $\mu$; $b_{yz}$ is the
fraction of words in both balls. The index $j$ counts common labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(3), p. 158 asks for a variance upper bound.
Here the full second moment, including disjoint witness pairs, is evaluated exactly as a finite
overlap sum. -/
theorem witness_second_moment (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (M n e s : ℕ) :
    univ.expect (fun C : Fin M → Fin n → A ↦ (witnesses e s C : ℝ) ^ 2) =
      overlapMoment A M n e s := by
  unfold overlapMoment
  let f (y z : Word n A) (j : ℕ) := density (Fintype.card A) n e ^ (2 * (s - j)) *
    (((Hamming.ball y e ∩ Hamming.ball z e).card : ℝ) / (Fintype.card A : ℝ) ^ n) ^ j
  let D := index A n M s
  have sqr (C : Book M n A) : (witnesses e s C : ℝ) ^ 2 =
      ∑ u ∈ D, ∑ v ∈ D, hit e u C * hit e v C := by rw [expand_count, sq, sum_mul_sum]
  have joint (u v : Word n A × Finset (Fin M)) (hu : u ∈ D) (hv : v ∈ D) :
      univ.expect (fun C ↦ hit e u C * hit e v C) = f u.1 v.1 (u.2 ∩ v.2).card := by
    have eq (C : Book M n A) : hit e u C * hit e v C =
        if C ∈ event e u.1 u.2 ∩ event e v.1 v.2 then 1 else 0 := by
      by_cases h : C ∈ event e u.1 u.2 <;> simp [hit, h]
    have hc := (mem_powersetCard.mp (mem_product.mp hu).2).2
    have hc' := (mem_powersetCard.mp (mem_product.mp hv).2).2
    simp_rw [eq]; rw [ind_mean, joint_fraction _ _ _ _ _ (hc.trans hc'.symm), hc]
  simp_rw [sqr, expect_sum_comm]
  rw [sum_congr rfl fun u hu ↦ sum_congr rfl fun v hv ↦ joint u v hu hv]
  simp only [D, index, sum_product]
  have inner (y : Word n A) (S : Finset (Fin M)) (hS : S ∈ sets M s) :
      ∑ z : Word n A, ∑ T ∈ sets M s, f y z (S ∩ T).card =
      ∑ z : Word n A, ∑ j ∈ range (s + 1), (s.choose j * (M - s).choose (s - j) : ℕ) * f y z j :=
    sum_congr rfl fun z _ ↦ strata S (mem_powersetCard.mp hS).2 _
  rw [sum_congr rfl fun y _ ↦ sum_congr rfl fun S hS ↦ inner y S hS]
  simp [sets, ← mul_sum, f]

/-- **Variance and second-moment failure bound.** For $M$ iid uniform length-$n$ words over a
nonempty finite alphabet of size $q$, let $s=L+1$, and let $m=q^n\binom Ms\mu^s$ and $b$ be
the exact mean and overlap-stratified second moment of the radius-$e$ witness count $W$.
Then the variance is $b-m^2$, and the probability of at least one oversized message list is
at least $m^2/b$. If no witness is possible, $m=b=0$ and the quotient is zero by convention.
No asymptotic estimate for ball intersections is assumed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.20(1)–(3), pp. 157–158 asks for the zero-witness
criterion and moment bounds. Here exact finite moments give variance $b-m^2$ and failure
probability at least $m^2/b$; no asymptotic failure exponent is asserted.
-/
theorem variance_and_failure (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A] (M n e L : ℕ) :
    let s := L + 1
    let m := (Fintype.card A : ℝ) ^ n * M.choose s * density (Fintype.card A) n e ^ s
    let b := overlapMoment A M n e s
    univ.expect (fun C : Fin M → Fin n → A ↦ ((witnesses e s C : ℝ) - m) ^ 2) = b - m ^ 2 ∧
    m ^ 2 / b ≤ univ.expect (fun C : Fin M → Fin n → A ↦ if 0 < witnesses e s C then 1 else 0) := by
  let s := L + 1
  let W (C : Book M n A) := (witnesses e s C : ℝ)
  let m := (Fintype.card A : ℝ) ^ n * M.choose s * density (Fintype.card A) n e ^ s
  let b := overlapMoment A M n e s
  let I (C : Book M n A) : ℝ := if 0 < witnesses e s C then 1 else 0
  have hm : univ.expect W = m := witness_mean A M n e s
  have hb : univ.expect (fun C ↦ W C ^ 2) = b := witness_second_moment A M n e s
  constructor
  · change univ.expect (fun C ↦ (W C - m) ^ 2) = b - m ^ 2
    have he (C) : (W C - m) ^ 2 = W C ^ 2 - W C * (2 * m) + m ^ 2 := by ring
    simp_rw [he]
    rw [expect_add_distrib, expect_sub_distrib, ← expect_mul, expect_const univ_nonempty, hm, hb]
    ring
  · change m ^ 2 / b ≤ univ.expect I
    have hit_eq (C) : I C * W C = W C := by
      by_cases h : witnesses e s C = 0 <;> simp [I, W, h, Nat.pos_of_ne_zero]
    have sq_eq (C) : I C ^ 2 = I C := by dsimp [I]; split <;> norm_num
    have cs := sum_mul_sq_le_sq_mul_sq univ I W
    simp_rw [hit_eq, sq_eq] at cs
    let d : ℝ := Fintype.card (Book M n A)
    have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
    have hsum (f : Book M n A → ℝ) : ∑ C, f C = univ.expect f * d := by
      rw [expect_eq_sum_div_card, card_univ]; exact (div_mul_cancel₀ _ hd.ne').symm
    rw [hsum W, hsum I, hsum (fun C ↦ W C ^ 2), hm, hb] at cs
    have hpos : 0 ≤ b := hb ▸ by rw [expect_eq_sum_div_card]; positivity
    have hi : 0 ≤ univ.expect I := by
      rw [expect_eq_sum_div_card]
      exact div_nonneg (sum_nonneg fun C _ ↦ ite_nonneg zero_le_one le_rfl) (Nat.cast_nonneg _)
    rcases hpos.eq_or_lt with h | h
    · simpa [← h] using hi
    · apply (div_le_iff₀ h).mpr
      apply le_of_mul_le_mul_right (a := d ^ 2) _ (sq_pos_of_pos hd)
      nlinarith only [cs]

end MathlibExt.Combinatorics.Coding.ListWitnessSecondMoment
