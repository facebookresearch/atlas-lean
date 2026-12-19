/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Stratified estimation of a finite union

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30. Vadhan samples uniformly from tagged
clause–assignment occurrences and keeps first witnesses. The fixed per-clause sampling plan here
is different, and its variance is proved here without claiming that unknown allocation
parameters can be found efficiently. The integer optimum is credited in the docstrings of
`allocation` and `optimal`.
-/

@[expose] public section
namespace ProbabilityTheory.StratifiedCoverCounting
open Finset
open scoped BigOperators

-- Proof-internal uniform mean; the public statements use Mathlib's `𝔼 x, g x`.
private noncomputable def mean {A : Type*} [Fintype A] (g : A → ℝ) := (∑ x, g x) / Fintype.card A

private lemma expect_eq {A : Type*} [Fintype A] (g : A → ℝ) : 𝔼 x, g x = mean g :=
  Fintype.expect_eq_sum_div_card g

private lemma linear {I A : Type*} [Fintype I] [Fintype A] (g : I → A → ℝ) :
    mean (fun x ↦ ∑ i, g i x) = ∑ i, mean (g i) := by
  simp only [mean,← sum_div]; rw [sum_comm]

private lemma factor {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*} [∀ i, Fintype (A i)]
    (g : (i : I) → A i → ℝ) : mean (fun x : (j : I) → A j ↦ ∏ i, g i (x i)) = ∏ i, mean (g i) := by
  simp only [mean,← Fintype.prod_sum,Fintype.card_pi,Nat.cast_prod,prod_div_distrib]

private lemma one {A : Type*} [Fintype A] [Nonempty A] : mean (fun _ : A ↦ (1:ℝ)) = 1 := by
  simp [mean,Fintype.card_ne_zero]

private lemma coord {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i : I) (g : A i → ℝ) :
    mean (fun x : (j : I) → A j ↦ g (x i)) = mean g := by
  let G (j : I) (z : A j) : ℝ := if h : j = i then g (h ▸ z) else 1
  have E (x : (j : I) → A j) : (∏ j, G j (x j)) = g (x i) := by simp [G]
  simp_rw [← E]; rw [factor]; have H j : mean (G j) = if j = i then mean g else 1 := by
    by_cases h : j = i
    · subst j; simp [G]
    · simp [G,h,one]
  simp [H]

private lemma cross {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (i j : I) (ne : i ≠ j)
    (g : A i → ℝ) (h : A j → ℝ) :
    mean (fun x : (l : I) → A l ↦ g (x i)*h (x j)) = mean g * mean h := by
  let G (l : I) (z : A l) : ℝ := if q : l=i then g (q ▸ z) else 1
  let H (l : I) (z : A l) : ℝ := if q : l=j then h (q ▸ z) else 1
  have E (x : (l : I) → A l) : (∏ l, G l (x l)*H l (x l)) = g (x i)*h (x j) := by
    rw [prod_mul_distrib]; simp [G,H]
  simp_rw [← E]; rw [factor (fun i z ↦ G i z * H i z)]
  have L (l : I) : mean (fun z ↦ G l z * H l z) = (if l=i then mean g else 1) *
      (if l=j then mean h else 1) := by
    by_cases a : l=i <;> by_cases b : l=j
    · exact (ne (a.symm.trans b)).elim
    · subst l; simp [G,H,ne]
    · subst l; simp [G,H,ne.symm]
    · simp [G,H,a,b,one]
  simp_rw [L]; rw [prod_mul_distrib]; simp

/-- **Exact mean squared error for independent centered stratum draws.** Let $J$ be a finite
set of draw slots and give each slot $j$ its own finite nonempty outcome space. Sample the
full product uniformly. If the score at each slot has mean zero on its own space, the summed
score has mean zero and its second moment is the sum of the individual second moments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, repeats sampling from an occurrence space. This identity allows a
different finite space at each fixed slot. -/
theorem independent_slots {J : Type*} [Fintype J] [DecidableEq J] {A : J → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] (g : (j : J) → A j → ℝ)
    (hz : ∀ j, 𝔼 y, g j y = 0) :
    𝔼 x : (j : J) → A j, ∑ j, g j (x j) = 0 ∧
    𝔼 x : (j : J) → A j, (∑ j, g j (x j))^2 = ∑ j, 𝔼 y, (g j y)^2 := by
  simp only [expect_eq] at hz ⊢
  constructor
  · simp_rw [linear,coord,hz,sum_const_zero]
  · have eq (x : (j : J) → A j) : (∑ j, g j (x j))^2 = ∑ i, ∑ j, g i (x i)*g j (x j) := by
      rw [sq,sum_mul_sum]
    simp_rw [eq,linear]; apply sum_congr rfl; intro i _
    rw [sum_eq_single i]
    · simp only [← sq]; exact coord i (fun y ↦ (g i y)^2)
    · intro j _ ne; rw [cross i j ne.symm,hz,zero_mul]
    · simp

/-- **Stratified cover estimate.** A finite family of nonempty clauses is represented by its
rows of satisfying assignments. Give each covered assignment a single owner row containing
it. In row $i$ draw $n_i>0$ assignments uniformly with replacement; each successful ownership
test contributes $|S_i|/n_i$ to the estimate. Draws in different slots are independent, even
if two rows contain some of the same assignments. A first satisfied clause is one owner rule.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, pp. 29–30, draws uniformly from clause–assignment pairs and counts first
witnesses. Here the number of draws in each row is fixed in advance. -/
noncomputable def estimate {I X : Type*} [Fintype I] [DecidableEq I] (S : I → Finset X)
    (owner : X → I) (n : I → ℕ) (x : (j : (i : I) × Fin (n i)) → ↥(S j.1)) :=
  ∑ j, if owner (x j).val = j.1 then (S j.1).card / (n j.1 : ℝ) else 0

private lemma row_moments {A : Type*} [Fintype A] [Nonempty A] (b : A → Bool) {n : ℕ} (hn : 0 < n) :
    let N := (Fintype.card A : ℝ); let k := ((univ.filter fun x ↦ b x).card : ℝ)
    let g (x : A) := (if b x then N/n else 0) - k/n
    mean g = 0 ∧ mean (fun x ↦ (g x)^2) = k*(N-k)/(n:ℝ)^2 := by
  intro N k g
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h₁ : ∑ x, (if b x then N/n else 0) = k*(N/n) := by simp [k,sum_ite]
  have h₂ : ∑ x, (if b x then N/n else 0)^2 = k*(N/n)^2 := by simp [k,ite_pow,sum_ite]
  have Nn : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · simp only [mean,g,sum_sub_distrib,h₁,sum_const,card_univ,nsmul_eq_mul]; change _ / N = 0
    dsimp [N] at *; field_simp; ring
  · have exp (x : A) : (g x)^2 =
        (if b x then N/n else 0)^2 - 2*(k/n)*(if b x then N/n else 0) + (k/n)^2 := by
      dsimp [g]; ring
    simp only [mean,exp,sum_add_distrib,sum_sub_distrib,← mul_sum,h₁,h₂,
      sum_const,card_univ,nsmul_eq_mul]
    change (_ - _ + N * _) / N = _; field_simp; ring

/-- **Exact stratified variance for a covered population.** For a finite family of nonempty
finite rows covering a finite population $X$, choose a row containing each $x\in X$ as its
owner. With $n_i>0$ independent uniform draws per row, put $a_i$ equal to the number owned
by row $i$ and $w_i$ to its cardinality. Then the estimate has expectation $|X|$ and mean
squared error $\sum_i a_i(w_i-a_i)/n_i$. To count a union in a larger universe, take $X$ to
be the covered subset; no membership test is made on an uncovered point.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, use a random occurrence count for DNF. The
row-stratified estimator and its variance formula are proved here. -/
theorem cover {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X]
    (S : I → Finset X) (hnon : ∀ i, (S i).Nonempty) (owner : X → I) (hm : ∀ x, x ∈ S (owner x))
    (n : I → ℕ) (hn : ∀ i, 0 < n i) :
    let a (i : I) := ((univ.filter fun x ↦ owner x = i).card : ℝ)
    𝔼 x, estimate S owner n x = Fintype.card X ∧
      𝔼 x, (estimate S owner n x - Fintype.card X)^2 =
        ∑ i, a i * ((S i).card - a i) / n i := by
  classical
  intro a
  simp only [expect_eq]
  let J := (i : I) × Fin (n i)
  let A (j : J) := ↥(S j.1)
  let (i : I) : Nonempty ↥(S i) := (hnon i).to_subtype
  let g (j : J) (x : A j) :=
    (if owner x.val = j.1 then (S j.1).card / (n j.1 : ℝ) else 0) - a j.1/n j.1
  have sumA : ∑ i, a i = Fintype.card X := by
    simp only [a,← Nat.cast_sum]
    exact_mod_cast (by simpa using sum_card_fiberwise_eq_card_filter (univ : Finset X) univ owner
      : (∑ i, (univ.filter fun x ↦ owner x = i).card) = Fintype.card X)
  have H (j : J) := row_moments (A := A j) (fun x ↦ decide (owner x.val = j.1)) (hn j.1)
  have count (i : I) : (univ.filter (fun x : ↥(S i) ↦ owner x.val = i)).card =
      (univ.filter fun x : X ↦ owner x = i).card := by
    have eq : ((univ.filter fun x : ↥(S i) ↦ owner x.val = i).map (Function.Embedding.subtype _)) =
        univ.filter fun x : X ↦ owner x = i := by
      ext x; simp only [mem_map,mem_filter,mem_univ,true_and]; constructor
      · rintro ⟨z,h,rfl⟩; exact h
      · intro h; exact ⟨⟨x,h ▸ hm x⟩,h,rfl⟩
    rw [← eq,card_map]
  have moments (j : J) : mean (g j) = 0 ∧ mean (fun x ↦ (g j x)^2) =
      a j.1*((S j.1).card-a j.1)/(n j.1 : ℝ)^2 := by
    simpa only [A,Fintype.card_coe,decide_eq_true_eq,count,g,a] using H j
  have indep := independent_slots g (fun j ↦ by rw [expect_eq]; exact (moments j).1)
  simp only [expect_eq] at indep
  have charge : (∑ j : J, a j.1/n j.1) = Fintype.card X := by
    rw [Fintype.sum_sigma]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    convert sumA using 1; apply sum_congr rfl; intro i _
    field_simp [Nat.cast_ne_zero.mpr (hn i).ne']
  have E (x : (j : J) → A j) : ∑ j, g j (x j) = estimate S owner n x - Fintype.card X := by
    simp only [g,sum_sub_distrib,charge,estimate,J]
  have V := indep.2; simp_rw [E] at V
  rw [Fintype.sum_sigma] at V
  simp only [moments,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at V
  refine ⟨?_,V.trans ?_⟩
  · have M := indep.1; simp_rw [E] at M
    simp only [mean,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sub_div] at M
    dsimp only [mean]
    have hp : (Fintype.card ((j : J) → A j) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp at M ⊢; linarith
  · apply sum_congr rfl; intro i _; have h := hn i; field_simp


/-- **Variance objective for a sampling allocation.** For finitely many rows with nonnegative
variance numerators $v_i$ and fixed positive sample counts $n_i$, sum $v_i/n_i$. In the
cover estimator the numerator is the product of the owned and unowned counts in that row.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34 and Algorithm 2.35, pp. 29–30, address randomized counting.
T. Wright, *A Simple Method of Exact Optimal Sample Allocation under Stratification with Any Mixed
Constraint Patterns*, U.S. Census Bureau Research Report Series (Statistics #2014-07), Section 3,
equations (7)–(13) and Exact Optimal Allocation Algorithm I, for minimizing this objective over
integer allocations (not read; unverified). -/
noncomputable def cost {I : Type*} [Fintype I] (v : I → ℝ) (n : I → ℕ) := ∑ i, v i / n i

private noncomputable def saving (v : ℝ) (n : ℕ) := v / (n : ℝ) / (n+1)
private lemma price_bound {v p : ℝ} (hv : 0 ≤ v) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (buy : saving v n ≤ p) (sell : 1 < n → p ≤ saving v (n - 1)) :
    p*((n:ℝ)-m) ≤ v/m - v/n := by
  have N : (0:ℝ) < n := by exact_mod_cast hn
  have M : (0:ℝ) < m := by exact_mod_cast hm
  rcases lt_trichotomy n m with lt | rfl | gt
  · have L : (n:ℝ)+1 ≤ m := by exact_mod_cast lt
    have nn : 0 ≤ saving v n := by dsimp [saving]; positivity
    have pp : 0 ≤ p := nn.trans buy
    have gain : v ≤ p*n*(n+1) := by
      dsimp [saving] at buy; field_simp at buy; nlinarith only [buy]
    have x : v ≤ p*n*m := gain.trans (mul_le_mul_of_nonneg_left L (mul_nonneg pp N.le))
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr (show (n:ℝ) ≤ m by linarith))]
  · simp
  · have big : 1 < n := by omega
    have NN : (0:ℝ) < n-1 := by linarith [show (1:ℝ) < n by exact_mod_cast big]
    have L : (m:ℝ) ≤ n-1 := by linarith [show (m:ℝ)+1 ≤ n by exact_mod_cast gt]
    have s := sell big; dsimp [saving] at s; rw [Nat.cast_sub (by omega : 1 ≤ n)] at s
    push_cast at s; field_simp at s; have gain : p*n*(n-1) ≤ v := by nlinarith only [s]
    have x : p*n*m ≤ v := by
      by_cases pp : 0 ≤ p
      · exact (mul_le_mul_of_nonneg_left L (mul_nonneg pp N.le)).trans gain
      · exact (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pp) N.le) M.le).trans hv
    field_simp
    nlinarith only [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr (show (m:ℝ) ≤ n by linarith))]

private lemma certify {I : Type*} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (n m : I → ℕ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 < m i) (same : ∑ i, n i = ∑ i, m i) (p : ℝ)
    (buy : ∀ i, saving (v i) (n i) ≤ p) (sell : ∀ i, 1 < n i → p ≤ saving (v i) (n i - 1)) :
    cost v n ≤ cost v m := by
  have H := sum_le_sum (s := univ) (fun i _ ↦ price_bound (hv i) (hn i) (hm i) (buy i) (sell i))
  simp only [← mul_sum,sum_sub_distrib,← Nat.cast_sum,same,sub_self,mul_zero] at H
  exact sub_nonneg.mp H

/-- **Greedy integer allocation.** Given a finite nonempty index type and nonnegative row
variance numerators, initialize every sample count to one. For each extra draw choose a row
maximizing $v_i/[n_i(n_i+1)]$ and increment its count. This is a design using known row
parameters; those are not asserted to be available to a DNF counting algorithm.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Algorithm 2.35, p. 30, samples from the entire tagged population, for context.
T. Wright, *A Simple Method of Exact Optimal Sample Allocation under Stratification with Any Mixed
Constraint Patterns*, U.S. Census Bureau Research Report Series (Statistics #2014-07), Section 3,
equations (7)–(13) and Exact Optimal Allocation Algorithm I, gives this greedy allocation when
every numerator is positive, including any choice among tied rows (not read; unverified).
Allowing zero numerators is done here. -/
noncomputable def allocation {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I]
    (v : I → ℝ) : ℕ → I → ℕ
  | 0 => fun _ ↦ 1
  | t+1 => let n := allocation v t
           let i := ((univ : Finset I).exists_max_image
             (fun j ↦ v j / (n j : ℝ) / (n j + 1)) univ_nonempty).choose
           Function.update n i (n i+1)

/-- **The greedy allocation attains the least variance at every fixed budget.** For a finite
nonempty row set, nonnegative numerators and $t$ extra draws, the algorithm uses exactly
$|I|+t$ draws and every row gets at least one. No other positive integer allocation with
that same sum has smaller total variance. Ties need no special treatment.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, Theorem 2.34, p. 29, concerns approximate DNF counting, for context.
T. Wright, *A Simple Method of Exact Optimal Sample Allocation under Stratification with Any Mixed
Constraint Patterns*, U.S. Census Bureau Research Report Series (Statistics #2014-07), Section 3,
equations (7)–(13) and Exact Optimal Allocation Algorithm I, gives this greedy allocation and its
optimality when every numerator is positive, for any choice among tied rows (not read;
unverified). Allowing zero numerators is derived here. -/
theorem optimal {I : Type*} [Fintype I] [Nonempty I] [DecidableEq I] (v : I → ℝ)
    (hv : ∀ i, 0 ≤ v i) (t : ℕ) : let n := allocation v t
    (∀ i, 0 < n i) ∧ (∑ i, n i) = Fintype.card I + t ∧
      ∀ m : I → ℕ, (∀ i, 0 < m i) → (∑ i, m i) = Fintype.card I + t → cost v n ≤ cost v m := by
  have inv (t : ℕ) : let n := allocation v t
      (∀ i, 0 < n i) ∧ (∑ i, n i) = Fintype.card I + t ∧
      ∃ p, (∀ i, saving (v i) (n i) ≤ p) ∧ ∀ i, 1 < n i → p ≤ saving (v i) (n i-1) := by
    induction t with
    | zero =>
      obtain ⟨i,_,h⟩ := (univ : Finset I).exists_max_image (fun j ↦ saving (v j) 1) univ_nonempty
      exact ⟨fun _ ↦ by simp [allocation],by simp [allocation],_,fun j ↦ h j (mem_univ _),
        fun _ H ↦ by simp [allocation] at H⟩
    | succ t ih =>
      let n := allocation v t
      let ex := (univ : Finset I).exists_max_image (fun j ↦ saving (v j) (n j)) univ_nonempty
      let i := ex.choose; let p := saving (v i) (n i)
      have best (j : I) : saving (v j) (n j) ≤ p := ex.choose_spec.2 j (mem_univ _)
      let N := Function.update n i (n i+1)
      change (∀ j, 0 < N j) ∧ (∑ j, N j) = _ ∧ _
      obtain ⟨pos,sum,z,buy,sell⟩ := ih
      have sum' := sum_update_of_mem (mem_univ i) n (n i+1)
      have sum0 := sum_update_of_mem (mem_univ i) n (n i)
      rw [Function.update_eq_self] at sum0
      refine ⟨fun j ↦ ?_,by dsimp only [N]; rw [sum']; change (∑ j, n j) = _ at sum; omega,p,?_,?_⟩
      · by_cases e : j=i <;> simp [N,e,pos,n]
      · intro j; by_cases e : j=i
        · subst j; change saving (v i) (N i) ≤ p; rw [show N i = n i+1 by simp [N]]
          have hn : (0:ℝ) < n i := Nat.cast_pos.mpr (pos i)
          have hvv := hv i
          dsimp [p,saving]; push_cast; gcongr <;> linarith
        · change saving (v j) (N j) ≤ p; simpa [N,Function.update_of_ne e] using best j
      · intro j H; by_cases e : j=i
        · subst j; change p ≤ saving (v i) (N i-1); simp [N,p]
        · change p ≤ saving (v j) (N j-1); have eq : N j = n j := Function.update_of_ne e ..
          rw [eq]; apply (buy i).trans; apply sell; change 1 < N j at H; rwa [eq] at H
  obtain ⟨pos,sum,p,buy,sell⟩ := inv t
  exact ⟨pos,sum,fun m hm H ↦ certify v hv _ m pos hm (sum.trans H.symm) p buy sell⟩

end ProbabilityTheory.StratifiedCoverCounting
