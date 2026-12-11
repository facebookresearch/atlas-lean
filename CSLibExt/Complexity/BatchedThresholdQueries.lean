/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Tactic

/-!
# Exact minimax estimation for batched threshold queries

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23 and Proposition 2.25, pp. 24–25. Vadhan gives a deterministic
query lower bound for arbitrary bounded oracles under additive error one quarter. The promise of
ordered threshold data changes the problem: both sharp directions and the allocation result are
proved here.
-/

@[expose] public section
namespace Cslib.Complexity.BatchedThresholdQueries
open Finset

/-- **A deterministic batched query program.** The population has $N$ ordered positions.
A list of batch sizes is fixed beforehand; the actual positions in each batch may depend on
all previous answers. Within a batch they are chosen simultaneously, may repeat, and need
not be sorted. A skipped query is a known false reply; a leaf returns a rational estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, allows adaptive queries. This batched model separates
within-round from between-round dependence. -/
inductive Program (N : ℕ) : List ℕ → Type where
  | stop (value : ℚ) : Program N []
  | batch {b bs} (q : Fin b → Option (Fin N)) (next : Finset (Fin b) → Program N bs) :
      Program N (b :: bs)

/-- **Answer pattern for a simultaneous batch.** For a population with a true initial segment
of length $s$, collect the slots whose queried index belongs to that segment. A skipped slot
never enters the set. The set refers to slot indices, so repeated queries pose no ambiguity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, reasons with oracle replies. The batch representation here is
for ordered threshold tables. -/
def replies {N b : ℕ} (q : Fin b → Option (Fin N)) (s : ℕ) :=
  univ.filter fun i ↦ (q i).any (fun j ↦ decide (j.val < s))

/-- **Evaluation on an ordered threshold.** With hidden count $0≤s≤N$, the oracle is true
exactly at indices $0,\ldots,s-1$. At each round follow the child for the set of affirmative
query slots. Thus the target count is $s$ and for $N>0$ the target mean is $s/N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24, asks for the mean of an arbitrary bounded oracle. Here
the Boolean table has a single threshold. -/
def run {N : ℕ} : {bs : List ℕ} → Program N bs → ℕ → ℚ
  | _, .stop v, _ => v
  | _, .batch q next, s => run (next (replies q s)) s

/-- **Round capacity.** A batch of $b$ threshold probes can select at most $b+1$ distinct
branches as the unknown cut varies. Multiply those factors over the prescribed rounds; the
empty schedule has capacity one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, p. 24, gives a lower bound for unrestricted oracle inputs. This capacity
counts branches under the threshold promise only. -/
def capacity : List ℕ → ℕ
  | [] => 1
  | b :: bs => (b+1) * capacity bs

private theorem positive (bs : List ℕ) : 0 < capacity bs := by
  induction bs with
  | nil => decide
  | cons b bs ih => exact Nat.mul_pos (by omega) ih

private theorem nested {N b : ℕ} (q : Fin b → Option (Fin N)) {s t : ℕ} (h : s ≤ t) :
    replies q s ⊆ replies q t := by
  intro i; simp only [replies,mem_filter,mem_univ,true_and]; cases e : q i <;> simp; omega

private theorem patterns {N b : ℕ} (q : Fin b → Option (Fin N)) (S : Finset ℕ) :
    (S.image (replies q)).card ≤ b+1 := by
  have H := card_le_card_of_injOn (s := S.image (replies q)) (t := range (b+1)) Finset.card
    (fun z _ ↦ mem_range.mpr (by have h := card_le_univ z; simp at h; omega)) (by
      intro z hz w hw eq; obtain ⟨s,_,rfl⟩ := mem_image.mp hz; obtain ⟨t,_,rfl⟩ := mem_image.mp hw
      rcases le_total s t with h|h
      · exact eq_of_subset_of_card_le (nested q h) eq.ge
      · exact (eq_of_subset_of_card_le (nested q h) eq.le).symm)
  simpa using H

/-- **Capacity bounds the actual output image.** For any finite collection of hidden cuts and
any program with batch sizes $b_1,\ldots,b_r$, it produces at most $\prod_i(b_i+1)$ different
answers. This holds even if different branches choose unrelated positions in later rounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, argues from indistinguishable oracle responses. The exact
threshold branching factor for each round is proved here. -/
theorem outputs {N bs} (P : Program N bs) (S : Finset ℕ) :
    (S.image (run P)).card ≤ capacity bs := by
  induction P with
  | stop v => simp only [run,capacity]; exact card_le_one.mpr fun a ha b hb ↦ by
                obtain ⟨_,_,rfl⟩ := mem_image.mp ha; obtain ⟨_,_,rfl⟩ := mem_image.mp hb; rfl
  | @batch b bs q next ih =>
    let R := S.image (replies q)
    have sub : S.image (run (.batch q next)) ⊆ R.biUnion (fun z ↦ S.image (run (next z))) := by
      intro v hv; obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hs,mem_image_of_mem _ hs⟩
    calc
      _ ≤ _ := card_le_card sub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _i ∈ R, capacity bs := sum_le_sum fun i _ ↦ ih i
      _ = R.card * capacity bs := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (patterns q S)

/-- **A pair of separated cuts cannot be distinguished.** On $N$ positions let $Q$ be the
round capacity and $h=\lfloor N/Q\rfloor$. Every batched program returns an identical value
on two cuts in $[0,N]$ at least $h$ apart. When $h=0$ the two witnesses may coincide. This
is a lower bound for real-valued estimation, not just for exact decision trees.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, exhibits two general oracles sharing a deterministic
transcript. The spaced cut witnesses follow here from the capacity count. -/
theorem separated {N bs} (P : Program N bs) :
    ∃ s t : ℕ, t ≤ N ∧ s+N/capacity bs ≤ t ∧ run P s = run P t := by
  let Q := capacity bs; let h := N/Q
  let vals := (range (Q+1)).image (fun j ↦ j*h)
  have H := outputs P vals
  have size : (vals.image (run P)).card < (range (Q+1)).card := by
    simpa [Q] using Nat.lt_succ_of_le H
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun i ↦ run P (i*h)) size (fun i hi ↦ mem_image_of_mem _ (mem_image_of_mem _ hi))
  have bd : ∀ j ∈ range (Q+1), j*h ≤ N := fun j hj ↦
    (Nat.mul_le_mul_right h (by have := mem_range.mp hj; omega : j ≤ Q)).trans (Nat.mul_div_le N Q)
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨i*h,j*h,bd j hj,by simpa [Nat.add_mul,h] using Nat.mul_le_mul_right h lt,eq⟩
  · exact ⟨j*h,i*h,bd i hi,by simpa [Nat.add_mul,h] using Nat.mul_le_mul_right h gt,eq.symm⟩

/-- **Query an index if it exists.** For population length $N$, an index below $N$ is
queried normally and any greater index produces a skipped slot. No answer from outside the
oracle domain is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24, specifies a finite oracle domain. This optional query
implements endpoint clipping for the search here. -/
def probe (N a : ℕ) : Option (Fin N) := if h : a<N then some ⟨a,h⟩ else none
private lemma probe_eq {N s a : ℕ} (hs : s ≤ N) :
    (probe N a).any (fun j ↦ decide (j.val < s)) = decide (a<s) := by
  unfold probe; split <;> simp_all; omega

/-- **Midpoint of an adaptively selected block.** Given a positive integer terminal block
width $H$, start at a candidate lower endpoint. At a round with $b$ slots, test the $b$
boundaries between $b+1$ consecutive equal blocks of width $H$ times the remaining capacity.
A boundary beyond the population requires no query. At the leaf return the midpoint of the
last integer block; even widths intentionally give a half-integer estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, p. 24, permits adaptive oracle queries. The strategy here exploits a
monotone Boolean oracle, outside the lower bound's worst case. -/
def search (N H : ℕ) : (bs : List ℕ) → ℕ → Program N bs
  | [],lo => .stop (lo + ((H:ℚ)-1)/2)
  | _::bs,lo => let D := capacity bs * H
                .batch (fun j ↦ probe N (lo+(j.val+1)*D-1))
                  (fun z ↦ search N H bs (lo+z.card*D))

private lemma loc {N H : ℕ} (hH : 0 < H) (bs : List ℕ) (s lo : ℕ) (sN : s ≤ N)
    (low : lo ≤ s) (high : s < lo + capacity bs * H) :
    |run (search N H bs lo) s - s| ≤ ((H:ℚ)-1)/2 := by
  induction bs generalizing lo with
  | nil =>
    simp only [capacity,one_mul] at high; simp only [search,run,abs_le]; constructor <;>
      linarith [show (lo:ℚ) ≤ s by exact_mod_cast low,show (s:ℚ)+1 ≤ lo+H by exact_mod_cast high]
  | cons b bs ih =>
    let D := capacity bs*H; let idx := (s-lo)/D
    have pos : 0 < D := Nat.mul_pos (positive _) hH
    change s < lo+((b+1)*capacity bs)*H at high
    have ub : idx ≤ b := by apply Nat.le_of_lt_succ; apply (Nat.div_lt_iff_lt_mul pos).mpr
                            dsimp [D]; rw [Nat.mul_assoc] at high; omega
    have test (i : Fin b) : (probe N (lo+(i.val+1)*D-1)).any (fun j ↦ decide (j.val<s)) =
        decide (i.val < idx) := by
      rw [probe_eq sN]; congr 1; apply propext; have step := Nat.mul_pos (Nat.succ_pos i.val) pos
      rw [show i.val < idx ↔ (i.val+1)*D ≤ s-lo from Nat.le_div_iff_mul_le pos]
      simp only [Nat.succ_eq_add_one] at *; omega
    have cnt : (replies (fun i : Fin b ↦ probe N (lo+(i.val+1)*D-1)) s).card = idx := by
      unfold replies; simp_rw [test,decide_eq_true_eq]; rw [Fin.card_filter_val_lt,min_eq_right ub]
    simp only [search,run]; rw [cnt]; apply ih
    · have H₁ := Nat.mul_div_le (s-lo) D; change lo+idx*D ≤ s
      dsimp [idx]; rw [Nat.mul_comm] at H₁; omega
    · have H₂ := Nat.lt_mul_div_succ (s-lo) pos; change s < lo+idx*D+D
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm D] at H₂; dsimp [idx]; omega

/-- **Exact minimax radius for threshold counts.** On $N$ ordered positions, put $Q=\prod_i
(b_i+1)$ for the batch schedule. Some legal strategy has absolute count error at most
$\lfloor N/Q\rfloor/2$ on every cut. Conversely every strategy, including one with differently
chosen boundaries in each branch, has a cut on which it incurs at least that error. No
ceiling is taken before the division by two: estimates may be rational.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23 and Proposition 2.25, pp. 24–25, concern unrestricted bounded
oracles. The minimax formula for the promised threshold family is proved here. -/
theorem minimax (N : ℕ) (bs : List ℕ) : let h := N/capacity bs
    (∀ s ≤ N, |run (search N (h+1) bs 0) s - s| ≤ (h:ℚ)/2) ∧
      ∀ P : Program N bs, ∃ s ≤ N, (h:ℚ)/2 ≤ |run P s - s| := by
  intro h; constructor
  · intro s hs; have bound := Nat.lt_mul_div_succ N (positive bs)
    simpa [h] using loc (N := N) (H := h+1) (Nat.succ_pos _) bs s 0 hs (Nat.zero_le _)
      (by simp only [Nat.zero_add]; exact hs.trans_lt bound)
  · intro P; obtain ⟨s,t,ht,st,eq⟩ := separated P
    by_cases a : (h:ℚ)/2 ≤ |run P s - s|
    · exact ⟨s,(Nat.le_add_right ..).trans (st.trans ht),a⟩
    · refine ⟨t,ht,?_⟩; have H := abs_le.mp (le_of_lt (lt_of_not_ge a))
      rw [eq] at H; apply le_trans _ (neg_le_abs _); have R : (s:ℚ)+h ≤ t := by exact_mod_cast st
      linarith


private lemma price (q m : ℕ) : let z := ((q:ℚ)+2)/(q+1)
    ((m:ℚ)+1)/z^m ≤ (q+1)/z^q := by
  intro z; have pos : 0 < z := by dsimp [z]; positivity
  let f (i : ℕ) := ((i:ℚ)+1)/z^i
  have step (i : ℕ) : (f i ≤ f (i+1) ↔ i ≤ q) ∧ (f (i+1) ≤ f i ↔ q ≤ i) := by
    have h : (0:ℚ) < q+1 := by positivity
    dsimp only [f]; push_cast; rw [pow_succ]; constructor
    · rw [div_le_div_iff₀ (pow_pos pos _) (mul_pos (pow_pos pos _) pos)]
      rw [show ((i:ℚ)+1)*(z^i*z) = ((i+1)*z)*z^i by ring,
        mul_le_mul_iff_left₀ (pow_pos pos _)]
      dsimp [z]; rw [← mul_div_assoc,div_le_iff₀ h]; constructor <;> intro b
      · exact_mod_cast (show (i:ℚ) ≤ q by nlinarith only [b])
      · have : (i:ℚ) ≤ q := by exact_mod_cast b
        nlinarith only [this]
    · rw [div_le_div_iff₀ (mul_pos (pow_pos pos _) pos) (pow_pos pos _)]
      rw [show ((i:ℚ)+1)*(z^i*z) = ((i+1)*z)*z^i by ring,
        mul_le_mul_iff_left₀ (pow_pos pos _)]
      dsimp [z]; rw [← mul_div_assoc,le_div_iff₀ h]; constructor <;> intro b
      · exact_mod_cast (show (q:ℚ) ≤ i by nlinarith only [b])
      · have : (q:ℚ) ≤ i := by exact_mod_cast b
        nlinarith only [this]
  change f m ≤ f q; rcases le_total m q with small | big
  · have H (k : ℕ) (hk : m+k ≤ q) : f m ≤ f (m+k) := by
      induction k with
      | zero => simp
      | succ k ih => exact (ih (by omega)).trans ((step (m+k)).1.mpr (by omega))
    simpa [Nat.add_sub_of_le small] using H (q-m) (by omega)
  · have H (k : ℕ) : f (q+k) ≤ f q := by
      induction k with
      | zero => simp
      | succ k ih => exact ((step (q+k)).2.mpr (by omega)).trans ih
    simpa [Nat.add_sub_of_le big] using H (m-q)

private lemma aggregate (q : ℕ) (bs : List ℕ) : let z := ((q:ℚ)+2)/(q+1)
    (capacity bs:ℚ)/z^bs.sum ≤ ((q+1)/z^q)^bs.length := by
  intro z; induction bs with
  | nil => simp [capacity]
  | cons b bs ih =>
    simp only [capacity,Nat.cast_mul,Nat.cast_add,Nat.cast_one,List.sum_cons,List.length_cons,
      pow_add,pow_succ',← div_mul_div_comm]
    have P := price q b; change ((b:ℚ)+1)/z^b ≤ _ at P
    exact mul_le_mul P ih (by dsimp [z]; positivity) (by dsimp [z]; positivity)

/-- **Round sizes as equal as possible maximize capacity.** Fix $u+v$ rounds and a total of
$uq+v(q+1)$ queries. A schedule with $u$ batches of $q$ and $v$ batches of $q+1$ has capacity
$(q+1)^u(q+2)^v$, and no schedule with that length and sum has greater capacity. For a positive
round count, Euclidean division of any total budget gives such $q,u,v$. Since the radius
decreases with capacity, this allocation attains the least possible worst-case error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, is a query lower bound without a round schedule. The discrete
resource allocation for the promised ordered class is derived here. -/
theorem balance (q u v : ℕ) : let best := List.replicate u q ++ List.replicate v (q+1)
    best.length = u+v ∧ best.sum = u*q+v*(q+1) ∧ capacity best = (q+1)^u*(q+2)^v ∧
    ∀ bs : List ℕ, bs.length = u+v → bs.sum = u*q+v*(q+1) → capacity bs ≤ capacity best := by
  intro best
  have app (xs ys : List ℕ) : capacity (xs++ys) = capacity xs * capacity ys := by
    induction xs with
    | nil => simp [capacity]
    | cons x xs ih => simp [capacity,ih,Nat.mul_assoc]
  have rep (m j : ℕ) : capacity (List.replicate m j) = (j+1)^m := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,capacity,ih,pow_succ']
  have B : capacity best = _ := (app (List.replicate u q) (List.replicate v (q+1))).trans
    (congrArg₂ (·*·) (rep u q) (rep v (q+1)))
  refine ⟨by simp [best],by simp [best],B,fun bs len sum ↦ ?_⟩
  let z := ((q:ℚ)+2)/(q+1); have pos : 0 < z := by dsimp [z]; positivity
  have eq : ((q:ℚ)+1)*z = q+2 := by dsimp [z]; field_simp
  have C := aggregate q bs
  change (capacity bs:ℚ)/z^bs.sum ≤ (((q:ℚ)+1)/z^q)^bs.length at C
  rw [div_le_iff₀ (pow_pos pos _),len,sum] at C
  have val : (((q:ℚ)+1)/z^q)^(u+v)*z^(u*q+v*(q+1)) = (q+1)^u*(q+2)^v := by
    rw [pow_add,pow_add,Nat.mul_comm u,Nat.mul_comm v,pow_mul,pow_mul,pow_succ z q]
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow,← mul_assoc (((q:ℚ)+1)/z^q),
      div_mul_cancel₀ _ (pow_ne_zero _ pos.ne'),eq]
  rw [val] at C; rw [B]; exact_mod_cast C

/-- **Exact accuracy for the actual population mean.** On $N>0$ ordered positions the
density of the true initial segment of length $s$ is its count divided by $N$. If a program
reports its estimated count divided by $N$, the optimal worst-case error in density is
$\lfloor N/Q\rfloor/(2N)$, where $Q$ is its schedule capacity. This normalization does not
assume a dyadic population size or an integer-valued estimate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Proposition 2.25, pp. 24–25, gives a one-quarter-error lower bound for unrestricted
oracles. Both directions of this threshold-specific normalized formula are established here. -/
theorem mean_radius (N : ℕ) (hn : 0 < N) (bs : List ℕ) :
    let err (P : Program N bs) (s : ℕ) :=
      |run P s / N - ((univ.filter (fun i : Fin N ↦ i.val < s)).card : ℚ) / N|
    let rad := ((N/capacity bs : ℕ) : ℚ) / (2*N)
    (∃ P, ∀ s ≤ N, err P s ≤ rad) ∧ ∀ P, ∃ s ≤ N, rad ≤ err P s := by
  intro err rad
  have pos : (0:ℚ) < N := Nat.cast_pos.mpr hn
  have E (P s) (hs : s ≤ N) : err P s = |run P s - s|/N := by
    dsimp [err]; rw [Fin.card_filter_val_lt,min_eq_right hs,← sub_div,abs_div,abs_of_pos pos]
  obtain ⟨good,bad⟩ := minimax N bs
  constructor
  · refine ⟨search N (N / capacity bs + 1) bs 0,fun s hs ↦ ?_⟩
    rw [E _ s hs]; dsimp only [rad]; rw [← div_div]
    exact div_le_div_of_nonneg_right (good s hs) pos.le
  · intro P; obtain ⟨s,hs,h⟩ := bad P; refine ⟨s,hs,?_⟩
    rw [E _ s hs]; dsimp only [rad]; rw [← div_div]; exact div_le_div_of_nonneg_right h pos.le

end Cslib.Complexity.BatchedThresholdQueries
