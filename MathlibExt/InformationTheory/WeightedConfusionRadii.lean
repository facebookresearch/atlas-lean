/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Confusability thresholds under weighted substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.2–5.3 and Proposition 5.5(1), pp. 133–134. Vadhan gives the ordinary
equal-price criterion for open relative Hamming balls with integral scaled radius. The
heterogeneous prices, closed budgets, partition characterization and explicit imbalance bound are
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WeightedConfusionRadii
open Finset

variable {I A : Type*} [Fintype I] [DecidableEq I] [DecidableEq A]

/-- **Disagreement support.** For words on a finite coordinate set over an alphabet with
value equality, collect the positions whose symbols differ. No enumeration of the alphabet
is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133, counts discrepancies with equal coordinate probabilities. Here the
positions are retained individually. -/
def support (x y : I → A) : Finset I := univ.filter (fun i ↦ x i ≠ y i)

/-- **Cost of substitutions.** On a finite coordinate set, charge the specified nonnegative
integer price once per changed coordinate, including a possible price of zero. The alphabet
need not be finite. This cost is not normalized by block length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133, uses relative Hamming distance. The heterogeneous additive cost is
defined here. -/
def cost (w : I → ℕ) (x y : I → A) : ℕ := ∑ i ∈ support x y, w i

private lemma split_costs (u v : I → ℕ) (x y : I → A) (T : Finset I) (ht : T ⊆ support x y) :
    ∃ r : I → A, cost u x r = ∑ i ∈ T, u i ∧ cost v y r = ∑ i ∈ support x y \ T, v i := by
  let r := fun i ↦ if i ∈ T then y i else x i
  have left : support x r = T := by
    ext i; by_cases h : i ∈ T
    · have hxy : x i ≠ y i := (mem_filter.mp (ht h)).2; simp [support,r,h,hxy]
    · simp [support,r,h]
  have right : support y r = support x y \ T := by
    ext i; by_cases h : i ∈ T <;> simp [support,r,h,ne_comm]
  exact ⟨r,by rw [cost,left],by rw [cost,right]⟩

private lemma split_le (u v : I → ℕ) (x y r : I → A) :
    ∃ T ⊆ support x y, (∑ i ∈ T, u i) ≤ cost u x r ∧
      (∑ i ∈ support x y \ T, v i) ≤ cost v y r := by
  let T := support x y ∩ support x r
  refine ⟨T,inter_subset_left,?_,?_⟩
  · exact sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ ↦ Nat.zero_le _)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ Nat.zero_le _)
    intro i hi; simp only [T,support,mem_sdiff,mem_inter,mem_filter,mem_univ,true_and] at *; grind

/-- **When two different cost budgets allow the same received word.** Let $x,y$ be words on a
finite coordinate set over an alphabet $A$, let $u,v$ be natural price vectors and $a,b$
natural budgets. Every word $r$ over $A$ is an admissible received word, and a sender pays
the price of a coordinate whenever $r$ differs from its word there, whatever symbol $r$ has
there. Then some word $r$ has $\mathrm{cost}_u(x,r)\le a$ and $\mathrm{cost}_v(y,r)\le b$
if and only if some subset $T$ of the positions where $x$ and $y$ differ has
$\sum_{i\in T}u_i\le a$ and $\sum_{i\notin T}v_i\le b$, the second sum running over the
other differing positions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, splits disagreement positions for unweighted open balls at an
integral relative-radius count. The two price vectors and closed budgets here are local. -/
theorem overlap (u v : I → ℕ) (x y : I → A) (a b : ℕ) :
    (∃ r, cost u x r ≤ a ∧ cost v y r ≤ b) ↔
      ∃ T ⊆ support x y, (∑ i ∈ T, u i) ≤ a ∧ (∑ i ∈ support x y \ T, v i) ≤ b := by
  constructor
  · rintro ⟨r,h₁,h₂⟩; obtain ⟨T,ht,l,r'⟩ := split_le u v x y r
    exact ⟨T,ht,l.trans h₁,r'.trans h₂⟩
  · rintro ⟨T,ht,l,r'⟩; obtain ⟨r,h₁,h₂⟩ := split_costs u v x y T ht
    exact ⟨r,h₁.trans_le l,h₂.trans_le r'⟩

/-- **First common radius for a disagreement set.** For a finite set of differing coordinates
with nonnegative integer substitution prices, minimize the larger cost of the two parts of
its partition. This defines zero for the empty support and does not divide by the length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, gives an unweighted decoding threshold. The weighted partition
minimum is defined here. -/
def barrier (w : I → ℕ) (D : Finset I) : ℕ :=
  D.powerset.inf' D.powerset_nonempty (fun T ↦ max (∑ i ∈ T, w i) (∑ i ∈ D \ T, w i))

omit [Fintype I] in
private lemma best (w : I → ℕ) (D : Finset I) :
    ∃ T ⊆ D, barrier w D = max (∑ i ∈ T, w i) (∑ i ∈ D \ T, w i) := by
  obtain ⟨T,h,e⟩ := exists_mem_eq_inf' D.powerset_nonempty
    (fun T ↦ max (∑ i ∈ T, w i) (∑ i ∈ D \ T, w i)); exact ⟨T,mem_powerset.mp h,e⟩

/-- **The partition minimum is attained by a received word.** For a common price vector on
finitely many coordinates, the least possible worst cost from the two supplied words is their
partition barrier. This statement also applies to coincident words or zero-priced changes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definitions 5.2–5.3 and Proposition 5.5(1), pp. 133–134, discusses uniform symbol changes.
The exact weighted minimax and attainment are proved here. -/
theorem attained (w : I → ℕ) (x y : I → A) :
    IsLeast (Set.range fun r ↦ max (cost w x r) (cost w y r)) (barrier w (support x y)) := by
  obtain ⟨T,ht,eq⟩ := best w (support x y)
  obtain ⟨r,l,h⟩ := split_costs w w x y T ht
  refine ⟨⟨r,by change max (cost w x r) (cost w y r) = _; rw [l,h,eq]⟩,?_⟩; rintro _ ⟨v,rfl⟩
  obtain ⟨S,hs,h₁,h₂⟩ := split_le w w x y v
  apply le_trans (inf'_le _ (mem_powerset.mpr hs)); exact max_le_max h₁ h₂

/-- **Exact unique decoding with a common budget.** Given a nonempty message type, a word
encoder on finitely many positions, and natural coordinate prices, one total decoder corrects
all substitutions costing at most $b$ if and only if every pair of distinct messages has a
partition barrier strictly above $b$. The quantification is over messages, so noninjective
encoders and indistinguishable zero-priced differences are not implicitly excluded.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, gives the criterion for equal prices, open balls and integral
scaled radius. The closed-budget formulation with heterogeneous prices is proved here. -/
theorem decoder {M : Type*} [Nonempty M] (enc : M → I → A) (w : I → ℕ) (b : ℕ) :
    (∃ f : (I → A) → M, ∀ m r, cost w (enc m) r ≤ b → f r = m) ↔
      ∀ m n, m ≠ n → b < barrier w (support (enc m) (enc n)) := by
  classical
  constructor
  · rintro ⟨f,hf⟩ m n hmn; by_contra! low
    obtain ⟨r,hr⟩ := (attained w (enc m) (enc n)).1
    have both := max_le_iff.mp (hr.trans_le low)
    exact hmn ((hf m r both.1).symm.trans (hf n r both.2))
  · intro sep
    let pick (r : I → A) : M :=
      if h : ∃ m, cost w (enc m) r ≤ b then h.choose else Classical.arbitrary M
    refine ⟨pick,?_⟩; intro m r hm
    have e : ∃ n, cost w (enc n) r ≤ b := ⟨m,hm⟩
    change (if h : ∃ n, cost w (enc n) r ≤ b then h.choose else _) = m
    rw [dite_eq_left e]; by_contra ne
    have lb := (attained w (enc e.choose) (enc m)).2 ⟨r,rfl⟩
    exact (not_lt_of_ge (lb.trans (max_le e.choose_spec hm))) (sep _ _ ne)


section
omit [Fintype I]

/-- **Subset prices that are reachable.** For a finite coordinate set $D$ and natural prices
$w$, the finite set of totals $\sum_{i\in T}w_i$ over all subsets $T\subseteq D$. As a set
of numbers it keeps each total once, even when several subsets reach it; coordinates with
equal prices are all kept as separate coordinates. The empty subset gives the total zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, splits an unweighted disagreement set. The reachable-price
calculation is defined here. -/
def loads (w : I → ℕ) (D : Finset I) : Finset ℕ := D.powerset.image fun T ↦ ∑ i ∈ T, w i

/-- **Update the reachable prices at one new coordinate.** Adding a coordinate not already
present retains every former price and also gives its translate by the new price. This
recurrence computes the price set without enumerating words over the output alphabet.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133, uses unweighted discrepancies. The subset-price recurrence is
proved here. -/
theorem insert_load (w : I → ℕ) (D : Finset I) (j : I) (hj : j ∉ D) :
    loads w (insert j D) = loads w D ∪ (loads w D).image (w j + ·) := by
  unfold loads; rw [powerset_insert,image_union,image_image,image_image]
  congr 1; apply image_congr; intro T hT
  exact sum_insert (fun h ↦ hj ((mem_powerset.mp hT) h))

/-- **Compute the exact excess over half the distance.** With natural prices on a finite
set, twice the first common radius equals the total price plus the smallest imbalance
between the two sides of a partition. The imbalance is zero precisely for an equal split;
it can be positive even if the total price is even.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, gives the unit-price distance criterion in its open-ball
convention. The discrepancy correction is derived here. -/
theorem discrepancy (w : I → ℕ) (D : Finset I) :
    let W := ∑ i ∈ D, w i
    let L := loads w D
    ∃ b ∈ L, 2 * barrier w D = W + (max b (W-b) - min b (W-b)) ∧
      ∀ a ∈ L, max b (W-b) - min b (W-b) ≤ max a (W-a) - min a (W-a) := by
  intro W L; obtain ⟨T,hT,h⟩ := best w D
  have total (S : Finset I) (hs : S ⊆ D) : (∑ i ∈ D \ S, w i) = W - ∑ i ∈ S, w i := by
    have e := sum_sdiff (f := w) hs; dsimp [W]; omega
  rw [total T hT] at h
  refine ⟨∑ i ∈ T, w i,mem_image.mpr ⟨T,mem_powerset.mpr hT,rfl⟩,?_,?_⟩
  · have eq := sum_sdiff (f := w) hT; change _ + _ = W at eq; omega
  · intro a ha; obtain ⟨S,hs,rfl⟩ := mem_image.mp ha
    have bound := inf'_le (fun U ↦ max (∑ i ∈ U, w i) (∑ i ∈ D \ U, w i)) hs
    change barrier w D ≤ _ at bound; rw [total S (mem_powerset.mp hs)] at bound
    have h₁ := sum_sdiff (f := w) hT; have h₂ := sum_sdiff (f := w) (mem_powerset.mp hs)
    change _ + _ = W at h₁ h₂; omega

private lemma distribute (w : I → ℕ) (H : ℕ) (D : Finset I) (hD : ∀ i ∈ D, w i ≤ H) :
    ∃ S ⊆ D, (∑ i ∈ S, w i) ≤ (∑ i ∈ D \ S, w i) + H ∧
      (∑ i ∈ D \ S, w i) ≤ (∑ i ∈ S, w i) + H := by
  induction D using Finset.induction_on with
  | empty => exact ⟨∅,Subset.rfl,by simp,by simp⟩
  | @insert j D hj ih =>
    obtain ⟨S,sub,hl,hr⟩ := ih (fun i hi ↦ hD i (mem_insert_of_mem hi))
    have no : j ∉ S := fun h ↦ hj (sub h)
    have hj' := hD j (mem_insert_self ..)
    by_cases small : (∑ i ∈ S, w i) ≤ ∑ i ∈ D \ S, w i
    · have eq : insert j D \ insert j S = D \ S := by ext i; simp [mem_sdiff]; grind
      refine ⟨insert j S,insert_subset_insert j sub,?_⟩; rw [eq,sum_insert no]; omega
    · have eq : insert j D \ S = insert j (D \ S) := by ext i; simp [mem_sdiff]; grind
      have nd : j ∉ D \ S := fun h ↦ hj (mem_sdiff.mp h).1
      refine ⟨S,sub.trans (subset_insert ..),?_⟩; rw [eq,sum_insert nd]; omega

-- Proof method: the upper estimate comes from the partition built by assigning each new
-- coordinate to the currently cheaper side (`distribute`).
/-- **Bound the rounding loss by the largest coordinate price.** Let $D$ be a finite set of
coordinates with natural prices $w_i\le H$ for all $i\in D$, and $W=\sum_{i\in D}w_i$.
Then $W\le 2\,\mathrm{barrier}(w,D)$ and $2\,\mathrm{barrier}(w,D)\le W+H$; $D$ may be
empty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, treats equal coordinate prices. The explicit heterogeneous
rounding bound is proved here. -/
theorem rounding (w : I → ℕ) (D : Finset I) (H : ℕ) (h : ∀ i ∈ D, w i ≤ H) :
    (∑ i ∈ D, w i) ≤ 2 * barrier w D ∧ 2 * barrier w D ≤ (∑ i ∈ D, w i) + H := by
  obtain ⟨b,_,eq,_⟩ := discrepancy w D
  obtain ⟨S,hs,u,v⟩ := distribute w H D h; have e := sum_sdiff (f := w) hs
  have lb := inf'_le (fun T ↦ max (∑ i ∈ T, w i) (∑ i ∈ D \ T, w i)) (mem_powerset.mpr hs)
  change barrier w D ≤ _ at lb; omega

/-- **Recover the unit-cost threshold.** When every substitution costs one, the first common
closed radius is the ceiling of half the number of differing coordinates, including zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(1), p. 134, states the unique-decoding condition for open relative balls
with integral radius in coordinate units. This is the corresponding discrete closed-ball
threshold. -/
theorem unit (D : Finset I) : barrier (fun _ ↦ 1) D = (D.card+1)/2 := by
  have h := rounding (fun _ ↦ 1) D 1 (fun _ _ ↦ le_rfl)
  simp only [sum_const, smul_eq_mul, mul_one] at h; omega

end
end MathlibExt.InformationTheory.WeightedConfusionRadii
