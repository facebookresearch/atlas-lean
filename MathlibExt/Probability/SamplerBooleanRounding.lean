/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# When Boolean tests suffice for an averaging sampler

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30(1)–(2), p. 153. Vadhan describes real and Boolean averaging samplers by their
respective exceptional-row lists. Corollary 6.24(3), p. 186 (not read; unverified), gives the
Boolean-to-real conversion with slack equal to the error threshold, and the remark after Definition
3.29, p. 71 (not read; unverified), obtains the lower tail from the complementary test. The common
Boolean extremizer for convex losses follows from the maximum principle for convex functions on the
cube $[0,1]^Y$, the convex hull of the Boolean scores (Mathlib:
`ConvexOn.exists_ge_of_mem_convexHull`); D. Zuckerman, *Randomness-optimal oblivious sampling*,
author's preprint dated 12 December 1997, Lemma 2.6 (not read; unverified), reduces $[0,1]$ tests to
Boolean tests. For an arbitrary slack $s$, the argument of Vadhan's Proposition 6.23, pp. 185–186
(not read; unverified), run with $\log(1/s)$ extra bits of min-entropy, and Zuckerman's Propositions
2.7–2.8 (not read; unverified) give a count bound without the factor $1-e$. The factor $1-e$, the
positive-excess sum bound, the top-$k$ certificate and the counterexample to unchanged raw tails are
derived here.
-/

@[expose] public section
namespace ProbabilityTheory.SamplerBooleanRounding
open Finset
variable {X Y D : Type*} [Fintype X] [Fintype Y] [Fintype D]

/-- **Boolean score as a real indicator.** A choice of a subset of the finite output alphabet
is encoded by a bit at every symbol. Its score is one on the chosen symbols and zero elsewhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30(2), p. 153, uses Boolean tests for a sampler. The real-valued embedding of
the indicator is used here. -/
def bit (b : Y → Bool) (y : Y) : ℝ := if b y then 1 else 0

/-- **Signed sampling error.** For a finite seed-coordinate type and finite output alphabet,
a row $x$ supplies one output for each coordinate $j$. Subtract the uniform population mean
of $f$ from its empirical mean along this row, counting positions with multiplicity. The
usual average interpretation assumes nonempty coordinate and output types.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30, p. 153, formulates sampler failures via deviation above the population
mean. This definition uses the signed difference. -/
noncomputable def gap (G : X → D → Y) (x : X) (f : Y → ℝ) :=
  (∑ j, f (G x j)) / Fintype.card D - (∑ y, f y) / Fintype.card Y

private def p (f : Y → ℝ) (i : Y) (b : Bool) : ℝ := if b then f i else 1 - f i
private def prob (f : Y → ℝ) (b : Y → Bool) : ℝ := ∏ i, p f i (b i)

open scoped Classical in
private theorem prob_spec (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    (∀ b, 0 ≤ prob f b) ∧ ∑ b, prob f b = 1 ∧ ∀ y, ∑ b, prob f b * bit b y = f y := by
  classical
  have base (y : Y) : ∑ b : Bool, p f y b = 1 := by simp [p]
  refine ⟨fun b ↦ prod_nonneg (fun y _ ↦ ?_),?_,?_⟩
  · dsimp [p]; split_ifs
    · exact (hf y).1
    · exact sub_nonneg.mpr (hf y).2
  · unfold prob; rw [← Fintype.prod_sum]; simp only [base,prod_const_one]
  · intro y
    let w (i : Y) (b : Bool) : ℝ := if i = y then (if b then 1 else 0) else 1
    have W (b : Y → Bool) : (∏ i, w i (b i)) = bit b y := by simp [w,bit]
    have E : (∑ b, prob f b * bit b y) = ∏ i, ∑ j : Bool, (p f i j * w i j) := by
      rw [Fintype.prod_sum]; apply sum_congr rfl; intro b _; rw [prod_mul_distrib,W]; rfl
    rw [E]; have loc (i : Y) : (∑ j : Bool, p f i j * w i j) = if i = y then f y else 1 := by
      by_cases h : i = y
      · subst i; simp [p,w]
      · simp only [w,h,ite_false,mul_one]; exact base i
    simp_rw [loc]; simp

omit [Fintype X] in
open scoped Classical in
private lemma unbiased (G : X → D → Y) (x : X) (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ∑ b, prob f b * gap G x (bit b) = gap G x f := by
  classical
  have M := (prob_spec f hf).2.2
  simp only [gap,mul_sub,mul_div_assoc',sum_sub_distrib,← sum_div,mul_sum]
  congr 1 <;> rw [sum_comm] <;> simp only [M]

/-- **One Boolean test maximizes convex loss over all bounded tests.** On a finite row set,
finite coordinate set and finite output alphabet, allow nonnegative row weights and any
row-specific convex real loss on the signed sampling error. The same Boolean score attains
the worst summed loss over *all* real tests in $[0,1]$. The extremizer can depend on the
weights and losses, but is a single output test shared by all rows. This applies to squared
error and to positive excess above a threshold, not to an indicator of failure itself.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30(1)–(2), p. 153, characterizes the real and Boolean sampler conditions
separately. The statement follows from the maximum principle for convex functions on the cube
$[0,1]^Y$, the convex hull of the Boolean scores (Mathlib: `ConvexOn.exists_ge_of_mem_convexHull`).
D. Zuckerman, *Randomness-optimal oblivious sampling*, author's preprint dated 12 December 1997,
Lemma 2.6 (not read; unverified), reduces $[0,1]$ tests to Boolean threshold tests for the absolute
error. -/
theorem extremal (G : X → D → Y) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (L : X → ℝ → ℝ)
    (hL : ∀ x, ConvexOn ℝ Set.univ (L x)) :
    ∃ b : Y → Bool, ∀ f : Y → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
      ∑ x, w x * L x (gap G x f) ≤ ∑ x, w x * L x (gap G x (bit b)) := by
  classical
  let score (f : Y → ℝ) := ∑ x, w x * L x (gap G x f)
  obtain ⟨B,_,top⟩ := (univ : Finset (Y → Bool)).exists_max_image
    (fun b ↦ score (bit b)) univ_nonempty
  refine ⟨B,fun f hf ↦ ?_⟩
  obtain ⟨nn,one,_⟩ := prob_spec f hf
  have J (x : X) : L x (gap G x f) ≤ ∑ b, prob f b * L x (gap G x (bit b)) := by
    have H := (hL x).map_sum_le (fun b _ ↦ nn b) one (fun b _ ↦ Set.mem_univ (gap G x (bit b)))
    simpa only [smul_eq_mul,unbiased G x f hf] using H
  calc
    _ ≤ ∑ x, w x * (∑ b, prob f b * L x (gap G x (bit b))) :=
      sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (J x) (hw x))
    _ = ∑ b, prob f b * score (bit b) := by
      simp only [score,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro b _
      apply sum_congr rfl; intro x _; ring
    _ ≤ ∑ b, prob f b * score (bit B) :=
      sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (top b (mem_univ _)) (nn b)
    _ = _ := by rw [← sum_mul,one,one_mul]

private theorem hinge (e : ℝ) : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max (t-e) 0) := by
  refine ⟨convex_univ,?_⟩; intro x _ y _ a b ha hb hab; simp only [smul_eq_mul]; apply max_le
  · nlinarith only [mul_le_mul_of_nonneg_left (le_max_left (x-e) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (y-e) 0) hb,congrArg (fun t : ℝ ↦ t*e) hab]
  · positivity [le_max_right (x-e) (0:ℝ),le_max_right (y-e) (0:ℝ)]

omit [Fintype X] in
private lemma gap_le_one (G : X → D → Y) (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) (x : X) :
    gap G x f ≤ 1 := by
  have B : (∑ j : D, f (G x j)) ≤ ∑ _j : D, (1 : ℝ) := sum_le_sum (fun j _ ↦ (hf (G x j)).2)
  have Z := sum_nonneg (s := univ) (fun y _ ↦ (hf y).1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at B
  dsimp [gap]; by_cases h : Fintype.card D = 0
  · rw [h,Nat.cast_zero,div_zero]
    linarith [div_nonneg Z (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]
  · have bd := (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : (0:ℝ) < _)).mpr B
    linarith [div_nonneg Z (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]

/-- **Convert a one-sided Boolean tail bound to a real-score bound with slack.** Let a table
have finite row, coordinate and output sets. If for every Boolean test at most $k$ rows have
signed error strictly above $e$, where $0\le e\le1$, then for every real test in $[0,1]$ the
sum of the positive excesses above $e$ is at most $k(1-e)$. In particular the number above
$e+s$, multiplied by the slack $s$, is at most $k(1-e)$. Bounds are on counts, so repeated sample
positions and nonintegral thresholds require no rounding convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30, p. 153, relates each test class to its corresponding upper-tail lists;
Corollary 6.24(3), p. 186 (not read; unverified), gives the count bound $k/e$ in the case
$s=e$. For an arbitrary slack $s$, the count bound $k/s$ comes from the argument of
Proposition 6.23, pp. 185–186 (not read; unverified), run with $\log(1/s)$ extra bits of
min-entropy, and from D. Zuckerman, *Randomness-optimal oblivious sampling*, author's preprint dated
12 December 1997, Propositions 2.7–2.8 (not read; unverified).
The factor $1-e$ and the positive-excess sum bound are derived here. -/
theorem transfer (G : X → D → Y) {e s : ℝ} (he : e ∈ Set.Icc 0 1) (k : ℕ)
    (h : ∀ b : Y → Bool, (univ.filter fun x ↦ e < gap G x (bit b)).card ≤ k)
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    let E := ∑ x, max (gap G x f-e) 0
    E ≤ k*(1-e) ∧ (univ.filter fun x ↦ e+s < gap G x f).card * s ≤ E := by
  classical
  intro E
  obtain ⟨B,H⟩ := extremal G (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun _ ↦ _) (fun _ ↦ hinge e)
  have hb (y) : bit B y ∈ Set.Icc 0 1 := by dsimp [bit]; split_ifs <;> norm_num [Set.mem_Icc]
  have eq (b : X → ℝ) : (∑ x, max (b x-e) 0) = ∑ x ∈ univ.filter (fun x ↦ e < b x), (b x-e) := by
    rw [sum_filter]; apply sum_congr rfl; intro x _; split_ifs
    · apply max_eq_left; linarith
    · apply max_eq_right; linarith
  constructor
  · calc
      E ≤ ∑ x, max (gap G x (bit B)-e) 0 := by simpa only [E,one_mul] using H f hf
      _ = _ := eq _
      _ ≤ ∑ _x ∈ univ.filter (fun x ↦ e < gap G x (bit B)), (1-e) :=
        sum_le_sum fun i _ ↦ sub_le_sub_right (gap_le_one G (bit B) hb i) e
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]; gcongr <;> first | exact_mod_cast h B | linarith [he.2]
  · let S := univ.filter (fun x ↦ e+s < gap G x f)
    calc
      _ = ∑ _x ∈ S, s := by simp [S]
      _ ≤ ∑ x ∈ S, max (gap G x f-e) 0 := sum_le_sum (fun i hi ↦
        (show s ≤ gap G i f-e by linarith [(mem_filter.mp hi).2]).trans (le_max_left _ _))
      _ ≤ E := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ le_max_right _ _)


/-- **Column overload of a set of rows.** For a finite set $R$ of row labels, count how
often a specified output occurs across those rows, divide by the number of sample positions,
and subtract $|R|$ times its uniform population mass. Repeated samples contribute separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30, p. 153, relates row agreement to sampler error. This signed column
aggregate is used here to optimize a sum of errors. -/
noncomputable def column [DecidableEq Y] (G : X → D → Y) (R : Finset X) (y : Y) : ℝ :=
  ∑ x ∈ R, (((univ.filter fun j ↦ G x j = y).card : ℝ) / Fintype.card D - 1 / Fintype.card Y)

omit [Fintype X] in
private theorem collect [DecidableEq Y] (G : X → D → Y) (R : Finset X) (f : Y → ℝ) :
    (∑ x ∈ R, gap G x f) = ∑ y, column G R y * f y := by
  have F (x : X) : (∑ j, f (G x j)) = ∑ y, (univ.filter (fun j ↦ G x j = y)).card * f y := by
    rw [← sum_fiberwise univ (G x) (fun j ↦ f (G x j))]; apply sum_congr rfl; intro y _
    rw [← nsmul_eq_mul,← sum_const]; apply sum_congr rfl; intro j hj; rw [(mem_filter.mp hj).2]
  simp only [column,sum_mul,gap,F]; rw [sum_comm]; apply sum_congr rfl; intro x _
  simp only [sub_mul,sum_sub_distrib,div_mul_eq_mul_div,one_mul,← sum_div]

/-- **Sharp top-$k$ certificate from column overloads.** With finite row, coordinate and
output alphabets, fix a budget $k$ no larger than the row count. There is a set $R$ of $k$
rows such that, for every set $A$ of $k$ rows and every real score in $[0,1]$, the sum over $A$
of the signed row deviations is at most the total positive column overload of $R$, and the
Boolean test selecting the outputs whose column overload on $R$ is positive attains this value
on $R$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30(1)–(2), p. 153, treats one fixed score and its exceptional rows. The exact
top-sum certificate, its attaining test and the optimization over all scores are proved here. -/
theorem top_rows [DecidableEq Y] (G : X → D → Y) (k : ℕ) (hk : k ≤ Fintype.card X) :
    ∃ R : Finset X, R.card = k ∧
      (∀ A : Finset X, A.card = k → ∀ f : Y → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
        ∑ x ∈ A, gap G x f ≤ ∑ y, max (column G R y) 0) ∧
      (∑ x ∈ R, gap G x (bit (fun y ↦ decide (0 < column G R y)))) = ∑ y, max (column G R y) 0 := by
  classical
  let obj (A : Finset X) := ∑ y, max (column G A y) 0
  obtain ⟨R,hR,best⟩ := (univ.powersetCard k : Finset (Finset X)).exists_max_image obj
    (powersetCard_nonempty.mpr (by simpa using hk))
  refine ⟨R,(mem_powersetCard.mp hR).2,?_,?_⟩
  · intro A ha f hf; apply le_trans _ (best A (mem_powersetCard.mpr ⟨subset_univ _,ha⟩))
    rw [collect]; apply sum_le_sum; intro y _
    by_cases h : 0 ≤ column G A y
    · rw [max_eq_left h]; exact mul_le_of_le_one_right h (hf y).2
    · rw [max_eq_right (le_of_not_ge h)]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) (hf y).1
  · rw [collect]; apply sum_congr rfl; intro y _
    by_cases h : 0 < column G R y <;> simp [bit,h,max_def]

/-- **Two-sided error after Boolean-to-real conversion.** Assume finite row and nonempty
finite output and sample-coordinate alphabets. Suppose every Boolean score exceeds uniform
mean by more than $e\in[0,1]$ on at most $k$ rows. For any positive slack $s$, every real
score in $[0,1]$ has absolute row error exceeding $e+s$ on at most $2k(1-e)/s$ rows. The
factor two comes from the two signed tails, using the complementary score for the lower tail.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.3, Proposition 5.30, p. 153, distinguishes Boolean and real upper-tail lists; Corollary 6.24(3),
p. 186 (not read; unverified), for the one-sided conversion with slack $e$; the remark after
Definition 3.29, p. 71 (not read; unverified), for the lower tail through the complementary score;
the argument of Proposition 6.23, pp. 185–186 (not read; unverified), run with $\log(1/s)$ extra
bits of min-entropy, and D. Zuckerman, *Randomness-optimal oblivious sampling*, author's preprint
dated 12 December 1997, Propositions 2.7–2.8 (not read; unverified), for an arbitrary slack $s$,
the latter with two-sided errors; neither has the factor $1-e$, which is derived here. -/
theorem absolute [Nonempty D] [Nonempty Y] (G : X → D → Y) {e s : ℝ} (he : e ∈ Set.Icc 0 1)
    (hs : 0 < s) (k : ℕ) (hb : ∀ b : Y → Bool, (univ.filter fun x ↦ e < gap G x (bit b)).card ≤ k)
    (f : Y → ℝ) (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ((univ.filter fun x ↦ e+s < |gap G x f|).card : ℝ) ≤ (2*k*(1-e))/s := by
  classical
  let g y := 1-f y
  have hg y : g y ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (hf y).2,by dsimp [g]; linarith [(hf y).1]⟩
  have C (x) : gap G x g = -gap G x f := by
    simp only [gap,g,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,sub_div,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card D:ℝ) ≠ 0),
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card Y:ℝ) ≠ 0)]; ring
  let hi := univ.filter (fun x ↦ e+s < gap G x f); let lo := univ.filter (fun x ↦ e+s < gap G x g)
  have setEq : (univ.filter fun x ↦ e+s < |gap G x f|) = hi ∪ lo := by
    ext x; simp [hi,lo,C,lt_abs,lt_neg]
  have A : (hi.card : ℝ) * s ≤ k*(1-e) :=
    (transfer G (s := s) he k hb f hf).2.trans (transfer G (s := s) he k hb f hf).1
  have B : (lo.card : ℝ) * s ≤ k*(1-e) :=
    (transfer G (s := s) he k hb g hg).2.trans (transfer G (s := s) he k hb g hg).1
  rw [setEq,le_div_iff₀ hs]
  have U : ((hi ∪ lo).card : ℝ) ≤ hi.card + lo.card := by exact_mod_cast card_union_le hi lo
  nlinarith only [mul_le_mul_of_nonneg_right U hs.le,A,B]

end ProbabilityTheory.SamplerBooleanRounding
