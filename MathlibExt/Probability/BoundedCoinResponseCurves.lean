/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact response curves at a fixed cap on unknown-bias flips

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1 and Definition 6.1, pp. 167–168; §2.5, Problem 2.2, p. 41. Vadhan presents pairwise
fair-bit extraction from iid biased flips and asks a robustness question about uniform range
queries. The bounded-budget characterization `randomized` and its sufficiency construction are
due to V. Goyal and K. Sigman, *On simulating a class of Bernstein polynomials*, ACM
Transactions on Modeling and Computer Simulation (2012), doi:10.1145/2133390.2133396,
abstract, §1 and §2 (not read; unverified).
None of the results here is a claim about computational complexity classes.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Probability.BoundedCoinResponseCurves

open Finset Polynomial

/-- **Mass of an individual word.** Under a common iid bias $p$, every word with $j$ heads
in $n$ flips has this probability, including deterministic endpoints with the usual $0^0=1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 167, specifies independent flips of one unknown bias. This is the corresponding
fixed-length product mass, not a conditional success probability. -/
noncomputable def wordMass (n j : ℕ) (p : ℝ) := p^j * (1-p)^(n-j)

/-- **Output-one probability.** On a finite heads set $s$ the table $h(s)$ specifies the
chance of emitting one. Only entries on subsets of the first $n$ positions can be queried.
The independent auxiliary resource may implement arbitrary specified real probabilities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 167–168, describes a weak-source setting. This response model allows auxiliary
randomization and exact bias-dependent output instead of extraction. -/
noncomputable def response (n : ℕ) (h : Finset ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ s ∈ (range n).powerset, h s * wordMass n s.card p

/-- **Normalized Bernstein expansion.** At degree $n$ the basis already includes the binomial
multiplicity. Its coefficient at weight $j$ is therefore an average over that class, not a sum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 167–168, supplies source context only. This polynomial basis is used here to
characterize always-output procedures. -/
noncomputable def curve (n : ℕ) (c : ℕ → ℝ) (p : ℝ) :=
  ∑ j ∈ range (n+1), ((n.choose j : ℝ)*c j) * wordMass n j p

private def slice (n j : ℕ) := (range n).powersetCard j

private lemma slices (n j : ℕ) : (slice n j).card = n.choose j := by simp [slice]

private lemma total (n : ℕ) (h : Finset ℕ → ℝ) (p : ℝ) : response n h p =
    ∑ j ∈ range (n+1), (∑ s ∈ slice n j, h s) * wordMass n j p := by
  have ht j : (range n).powerset.filter (card · = j) = slice n j := by ext; simp [slice]
  rw [response,← sum_fiberwise_of_maps_to (g := card) (t := range (n+1)) (fun s hs ↦
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_card (mem_powerset.mp hs))))]
  apply sum_congr rfl; intro j _; rw [sum_mul]; apply Eq.trans (sum_congr rfl (fun s hs ↦
    congrArg (h s * ·) (congrArg (fun k ↦ wordMass n k p) (mem_filter.mp hs).2)))
  rw [ht]

private lemma by_count (n : ℕ) (c : ℕ → ℝ) : response n (fun s ↦ c s.card) = curve n c := by
  funext p; rw [total,curve]; apply sum_congr rfl; intro j _; congr 1
  rw [sum_congr (s₁ := slice n j) rfl fun s hs ↦ congrArg c (mem_powersetCard.mp hs).2]
  simp [slices]

/-- **Exact bounded-coin simulability.** For a natural hard cap $n$ and target $f$ on the
closed unit interval, some always-output randomized table has that response iff $f$ has a
degree-$n$ Bernstein representation with coefficients in $[0,1]$. Necessity averages the
table within each type. Sufficiency accepts at the tabulated probability for the head count;
the latter randomness is independent of the flips and not charged to their cap.

Sources: V. Goyal and K. Sigman, *On simulating a class of Bernstein polynomials*, ACM
Transactions on Modeling and Computer Simulation (2012), doi:10.1145/2133390.2133396,
abstract, §1 and §2 (not read; unverified), state this equivalence and its sufficiency
construction. Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §2.5, Problem 2.2, p. 41, asks about uniform integer
randomness. -/
theorem randomized (n : ℕ) (f : ℝ → ℝ) :
    (∃ h : Finset ℕ → ℝ, (∀ s ⊆ range n, h s ∈ Set.Icc 0 1) ∧ Set.EqOn f (response n h)
      (Set.Icc 0 1)) ↔ ∃ c : ℕ → ℝ, (∀ j ≤ n, c j ∈ Set.Icc 0 1) ∧ Set.EqOn f (curve n c)
        (Set.Icc 0 1) := by
  constructor
  · rintro ⟨h,hh,hf⟩; let c j := (∑ s ∈ slice n j, h s)/(n.choose j : ℝ)
    have hp j (hj : j ≤ n) : 0 < (n.choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj)
    refine ⟨c,fun j hj ↦ ⟨div_nonneg (sum_nonneg fun s hs ↦ (hh s (mem_powersetCard.mp hs).1).1)
      (hp j hj).le, (div_le_one (hp j hj)).mpr ?_⟩,?_⟩
    · simpa [slices] using sum_le_sum (s := slice n j)
        (fun s hs ↦ (hh s (mem_powersetCard.mp hs).1).2)
    · intro p h; rw [hf h,total,curve]; apply sum_congr rfl; intro j hj; congr 1
      dsimp [c]; field_simp [(hp j (by simpa using hj)).ne']
  · rintro ⟨c,hc,hf⟩; refine ⟨fun s ↦ c s.card,fun s hs ↦ hc _ (by simpa using card_le_card hs),?_⟩
    rwa [by_count]

/-- **Identifiability at fixed cap.** Even equality only on $0<p<1$ determines all $n+1$
normalized Bernstein coefficients. Clearing the denominator after $p=t/(1+t)$ gives a
polynomial in the odds with infinitely many positive roots; no endpoint observations are needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, p. 168, calls for one map independent of the source parameter. The fixed-degree
uniqueness statement for simulated response curves is derived here. -/
theorem unique (n : ℕ) (c e : ℕ → ℝ) (h : Set.EqOn (curve n c) (curve n e) (Set.Ioo 0 1)) :
    ∀ j ≤ n, c j = e j := by
  let v j := (n.choose j : ℝ)*(c j-e j)
  let P : ℝ[X] := ∑ j ∈ range (n+1), C (v j) * X^j
  have root (t : ℝ) (ht : 0 < t) : P.IsRoot t := by
    let d := 1+t; have hd : 0 < d := by dsimp [d]; linarith
    have H := h (x := t/d) ⟨div_pos ht hd,(div_lt_one hd).mpr (by dsimp [d]; linarith)⟩
    have move (j : ℕ) (hj : j ∈ range (n+1)) : d^n * (v j * wordMass n j (t/d)) = v j * t^j := by
      have hq : 1-t/d = 1/d := by dsimp [d]; field_simp; ring
      have he : d^n = d^j * d^(n-j) := by rw [← pow_add]; congr 1; have := mem_range.mp hj; omega
      rw [he,wordMass,hq,div_pow,div_pow,one_pow]; field_simp
    change eval t P = 0; simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    rw [← sum_congr rfl move,← mul_sum]; simp only [v,mul_sub,sub_mul,sum_sub_distrib]
    change d^n * curve n c (t/d) - d^n * curve n e (t/d) = 0; rw [H,sub_self]
  have hP := P.eq_zero_of_infinite_isRoot ((Set.Ioi_infinite (0 : ℝ)).mono fun t ht ↦ root t ht)
  intro j hj; have H := congrArg (fun Q : ℝ[X] ↦ Q.coeff j) hP
  have hv : v j = 0 := by
    simpa [P,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mem_range.mpr (Nat.lt_succ_of_le hj)] using H
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'))

/-- **Deterministic grid of coefficients.** Without auxiliary randomness, a total Boolean
rule gives exactly the curves with integer acceptance counts $0\le k_j\le\binom nj$ and
normalized coefficients $k_j/\binom nj$. Conversely one can select that many accepting
words independently in each weight class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.1, p. 168, considers deterministic maps. The integer grid for parameter-dependent,
always-output response curves is proved here. -/
theorem deterministic (n : ℕ) (f : ℝ → ℝ) :
    (∃ d : Finset ℕ → Bool, Set.EqOn f (response n (fun s ↦ if d s then 1 else 0)) (Set.Icc 0 1)) ↔
      ∃ k : ℕ → ℕ, (∀ j ≤ n, k j ≤ n.choose j) ∧
        Set.EqOn f (curve n (fun j ↦ k j / (n.choose j : ℝ))) (Set.Icc 0 1) := by
  classical
  have repr (d : Finset ℕ → Bool) (k : ℕ → ℕ)
      (h : ∀ j ≤ n, ((slice n j).filter (d · = true)).card = k j) :
      response n (fun s ↦ if d s then 1 else 0) = curve n (fun j ↦ k j / (n.choose j : ℝ)) := by
    funext p; rw [total,curve]; apply sum_congr rfl; intro j hj
    have hj' : j ≤ n := by simpa using hj
    rw [sum_boole,h j hj']; congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hj').ne']
  constructor
  · rintro ⟨d,hd⟩; let k j := ((slice n j).filter (d · = true)).card
    refine ⟨k,fun j _ ↦ (card_filter_le ..).trans_eq (slices n j),?_⟩
    rwa [← repr d k (by intros; rfl)]
  · rintro ⟨k,hk,hf⟩
    have pick j : ∃ T ⊆ slice n j, T.card = min (k j) (n.choose j) :=
      exists_subset_card_eq ((min_le_right ..).trans_eq (slices n j).symm)
    choose T sub card using pick
    let d s := decide (s ∈ T s.card)
    refine ⟨d,?_⟩; rw [repr d k]
    · exact hf
    intro j hj; have eqv : (slice n j).filter (d · = true) = T j := by
      ext s; constructor
      · intro h; obtain ⟨hs,hd⟩ := mem_filter.mp h
        simpa [d,(mem_powersetCard.mp hs).2] using hd
      · intro hs; have ht := sub j hs; exact mem_filter.mpr ⟨ht,by
          simpa [d,(mem_powersetCard.mp ht).2] using hs⟩
    rw [eqv,card,min_eq_left (hk j hj)]

private lemma split_response (n : ℕ) (h : Finset ℕ → ℝ) (p : ℝ) :
    response (n+1) h p = (1-p)*response n h p + p*response n (fun s ↦ h (insert n s)) p := by
  let T := (range n).powerset
  have hn (s : Finset ℕ) (hs : s ∈ T) : n ∉ s := fun hi ↦ Nat.lt_irrefl n
    (mem_range.mp (mem_powerset.mp hs hi))
  have dis : Disjoint T (T.image (insert n)) := by
    apply disjoint_left.mpr; intro s hs h; obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact hn _ hs (mem_insert_self ..)
  have inj : Set.InjOn (insert n) (T : Set (Finset ℕ)) := by
    intro u hu v hv he; simpa [hn u hu,hn v hv] using congrArg (fun s : Finset ℕ ↦ s.erase n) he
  rw [response,range_add_one,powerset_insert, sum_union dis, sum_image inj]; unfold response
  rw [mul_sum,mul_sum]; congr 1
  · apply sum_congr rfl; intro s hs; have hle : s.card ≤ n := by
      simpa using card_le_card (mem_powerset.mp hs)
    rw [wordMass,wordMass,show n+1-s.card = n-s.card+1 by omega,pow_succ]; ring
  · apply sum_congr rfl; intro s hs; rw [card_insert_of_notMem (hn s hs),wordMass,wordMass,
      Nat.add_sub_add_right,pow_succ]; ring

/-- **Padding and a last-flip branch.** A rule that stops before the cap may ignore the unused
flips: deleting the final position from the word table preserves its whole curve. More
generally the response of a branch is $(1-p)f_0+p f_1$. These identities do not depend on the bias.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, concerns randomized computation. The finite-word branch and padding
identities here establish the hard-cap interpretation. -/
theorem padding (n : ℕ) (h : Finset ℕ → ℝ) (p : ℝ) :
    response (n+1) h p = (1-p)*response n h p + p*response n (fun s ↦ h (insert n s)) p ∧
      response (n+1) (fun s ↦ h (s.erase n)) p = response n h p := by
  refine ⟨split_response ..,?_⟩; rw [split_response]; unfold response
  have hn (s : Finset ℕ) (hs : s ∈ (range n).powerset) : n ∉ s := fun hi ↦
    Nat.lt_irrefl n (mem_range.mp (mem_powerset.mp hs hi))
  have e s (hs : s ∈ (range n).powerset) : s.erase n = s := erase_eq_of_notMem (hn s hs)
  have e' s (hs : s ∈ (range n).powerset) : (insert n s).erase n = s := by simp [hn s hs]
  rw [sum_congr rfl (fun s hs ↦ congrArg (fun u ↦ h u * wordMass n s.card p) (e s hs)),
    sum_congr rfl (fun s hs ↦ congrArg (fun u ↦ h u * wordMass n s.card p) (e' s hs))]; ring

/-- **Degree elevation by retaining the old rule.** With one additional unused flip, take the
new coefficient at $j$ with numerator $\binom nj c_j+\binom n{j-1}c_{j-1}$, omitting the second
term at zero, and denominator $\binom{n+1}j$. These coefficients give the same degree-$(n+1)$
curve as $c$ at degree $n$, and for $j\le n+1$ they lie in $[0,1]$ whenever $c_j\in[0,1]$ for
all $j\le n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 167–168, discusses varying input lengths. This exact coefficient update by
partitioning padded words is established here. -/
theorem elevation (n : ℕ) (c : ℕ → ℝ) (hc : ∀ j ≤ n, c j ∈ Set.Icc 0 1) :
    let e j := ((n.choose j : ℝ)*c j + if j = 0 then 0 else (n.choose (j-1) : ℝ)*c (j-1)) /
      ((n+1).choose j : ℝ)
    (∀ j ≤ n+1, e j ∈ Set.Icc 0 1) ∧ curve (n+1) e = curve n c := by
  intro e; let h := fun s : Finset ℕ ↦ c (s.erase n).card
  have cell j : (∑ s ∈ slice (n+1) j, h s) = (n.choose j : ℝ)*c j +
      (if j = 0 then 0 else (n.choose (j-1) : ℝ)*c (j-1)) := by
    cases j with
    | zero => simp [slice,h]
    | succ j =>
      have hfree {s : Finset ℕ} {k : ℕ} (hs : s ∈ slice n k) : n ∉ s := fun hn ↦
        (Nat.lt_irrefl n) (mem_range.mp ((mem_powersetCard.mp hs).1 hn))
      have he : slice (n+1) (j+1) = slice n (j+1) ∪ (slice n j).image (insert n) := by
        simp only [slice,range_add_one,powersetCard_succ_insert (notMem_range_self (n := n))]
      have hd : Disjoint (slice n (j+1)) ((slice n j).image (insert n)) := by
        apply disjoint_left.mpr; intro s hs ht; obtain ⟨u,_,rfl⟩ := mem_image.mp ht
        exact hfree hs (mem_insert_self ..)
      have inj : Set.InjOn (insert n) (slice n j : Set (Finset ℕ)) := by
        intro u hu v hv eqv
        simpa [hfree hu,hfree hv] using congrArg (fun s : Finset ℕ ↦ s.erase n) eqv
      rw [he,sum_union hd,sum_image inj]
      rw [sum_congr rfl fun s hs ↦ show h s = c (j+1) by
        simp [h,hfree hs,(mem_powersetCard.mp hs).2],
        sum_congr rfl fun s hs ↦ show h (insert n s) = c j by
          simp [h,hfree hs,(mem_powersetCard.mp hs).2]]
      simp [slices]
  have hp j (hj : j ≤ n+1) : (0:ℝ) < (n+1).choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
  have val j : e j = (∑ s ∈ slice (n+1) j, h s)/((n+1).choose j : ℝ) := by rw [cell]
  constructor
  · intro j hj; rw [val]; have good s (hs : s ∈ slice (n+1) j) : h s ∈ Set.Icc 0 1 := by
      apply hc; have ht := (mem_powersetCard.mp hs).1
      have sub : s.erase n ⊆ range n := by
        intro i hi; have hi' := mem_erase.mp hi; have := mem_range.mp (ht hi'.2)
        exact mem_range.mpr (by omega)
      simpa using card_le_card sub
    refine ⟨div_nonneg (sum_nonneg fun s hs ↦ (good s hs).1) (hp j hj).le,
      (div_le_one (hp j hj)).mpr ?_⟩
    simpa [slices] using sum_le_sum (s := slice (n+1) j) (fun s hs ↦ (good s hs).2)
  · funext p; rw [← by_count n c,← (padding n (fun s ↦ c s.card) p).2]
    change curve (n+1) e p = response (n+1) h p; rw [total,curve]
    apply sum_congr rfl; intro j hj; rw [val]; field_simp [(hp j (by simpa using hj)).ne']

/-- **Interior rigidity.** For any finite cap and legal acceptance table, if the output
probability at one interior bias equals zero or one, the entire response is constant at that
value. Every word has strictly positive mass at an interior bias, even when the cap is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, pp. 167–168, considers unknown biases. The no-touching obstruction is for the present
bounded, always-output exact simulation model. -/
theorem rigid (n : ℕ) (h : Finset ℕ → ℝ) (hh : ∀ s ⊆ range n, h s ∈ Set.Icc 0 1)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {v : ℝ} (hv : v = 0 ∨ v = 1) (hit : response n h p = v) :
    ∀ x : ℝ, response n h x = v := by
  have norm (x : ℝ) : (∑ s ∈ (range n).powerset, wordMass n s.card x) = 1 := by
    have he := congrFun (by_count n (fun _ ↦ (1:ℝ))) x
    have H := add_pow x (1-x) n
    simpa [response,curve,wordMass,mul_comm (n.choose _ : ℝ),← H] using he
  have zero (q : Finset ℕ → ℝ) (hq : ∀ s ⊆ range n, 0 ≤ q s) (hz : response n q p = 0) :
      ∀ s ⊆ range n, q s = 0 := by
    have pos (s : Finset ℕ) : 0 < wordMass n s.card p :=
      mul_pos (pow_pos hp.1 _) (pow_pos (sub_pos.mpr hp.2) _)
    intro s hs; have H := (sum_eq_zero_iff_of_nonneg (fun u hu ↦
      mul_nonneg (hq u (mem_powerset.mp hu)) (pos u).le)).mp hz s (mem_powerset.mpr hs)
    exact (mul_eq_zero.mp H).resolve_right (pos s).ne'
  have allv s (hs : s ⊆ range n) : h s = v := by
    rcases hv with rfl|rfl
    · exact zero h (fun u hu ↦ (hh u hu).1) hit s hs
    · have hz : response n (fun u ↦ 1-h u) p = 0 := by
        simp only [response,sub_mul,one_mul,sum_sub_distrib,norm]; change 1 - response n h p = 0
        rw [hit,sub_self]
      exact (sub_eq_zero.mp (zero _ (fun u hu ↦ sub_nonneg.mpr (hh u hu).2) hz s hs)).symm
  intro x; unfold response; rw [sum_congr rfl (fun s hs ↦ congrArg (· * wordMass n s.card x)
    (allv s (mem_powerset.mp hs))),← mul_sum,norm,mul_one]

/-- **A single independent auxiliary tape.** For any finite family of prescribed probabilities
in $[0,1]$, there is a normalized nonnegative law on Boolean tapes whose $j$th flag has
probability $c_j$. It need not be uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.2, p. 41, considers uniform integer draws. This auxiliary product law permits
arbitrary fixed real probabilities, a different resource. -/
theorem auxiliary {J : Type*} [Fintype J] [DecidableEq J] (c : J → ℝ)
    (hc : ∀ j, c j ∈ Set.Icc 0 1) :
    ∃ q : (J → Bool) → ℝ, (∀ u, 0 ≤ q u) ∧ (∑ u, q u) = 1 ∧ ∀ j, (∑ u with u j, q u) = c j := by
  classical
  let k := fun j (v : Bool) ↦ if v then c j else 1-c j
  refine ⟨fun u ↦ ∏ j, k j (u j), fun u ↦ prod_nonneg fun j _ ↦ by
    dsimp [k]; split_ifs <;> first | exact (hc j).1 | exact sub_nonneg.mpr (hc j).2, ?_, ?_⟩
  · rw [← Fintype.prod_sum]; simp [k]
  · intro j; let w := fun i (v : Bool) ↦ if i = j ∧ v = false then 0 else k i v
    have hw (u : J → Bool) : (if u j then ∏ i, k i (u i) else 0) = ∏ i, w i (u i) := by
      cases h : u j
      · exact (prod_eq_zero (mem_univ j) (by simp [w,h])).symm
      · apply prod_congr rfl; intro i _; by_cases he : i = j <;> simp [w,he,h]
    rw [sum_filter]; simp_rw [hw]; rw [← Fintype.prod_sum,prod_eq_single j]
    · simp [w,k]
    · intro i _ he; simp [w,he,k]
    · simp

end MathlibExt.Probability.BoundedCoinResponseCurves
