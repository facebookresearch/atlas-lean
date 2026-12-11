/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Finite extraction from pseudoentropy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.14(1), pp. 277–278. The exercise asks for indistinguishability after applying an
efficient extractor to a pseudoentropy source. The finite test-class and seed-law bounds are
proved here; circuit or time closure must be supplied rather than inferred.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.PseudoentropyExtraction

open Finset

variable {A B S O L : Type*}

/-- **Finite law.** A nonnegative atom table with total one; its alphabet is thereby nonempty.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, uses binary sources. The finite table representation here also permits
arbitrary finite input and seed alphabets. -/
structure Law (A : Type*) [Fintype A] where
  mass : A → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

/-- **Uniform reference.** Each of the finitely many possible values has equal mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, uses uniform seed and output bits. Here the uniform reference works for
any nonempty finite alphabet. -/
noncomputable def uniform (A : Type*) [Fintype A] [Nonempty A] : Law A where
  mass _ := (Fintype.card A : ℝ)⁻¹
  nonneg _ := by positivity
  total := by simp [Fintype.card_ne_zero]

/-- **Finite expectation.** Weight a real-valued score by its law, without a sign requirement
on the score itself.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, asks about test probabilities; finite weighted sums are used here also
for mixtures and signed discrepancies. -/
noncomputable def avg [Fintype A] (p : Law A) (f : A → ℝ) : ℝ := ∑ x, p.mass x * f x

/-- **Acceptance of a deterministic test.** Return the probability of a true answer.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, compares acceptance probabilities; here the test is a Boolean function
on any finite alphabet. -/
noncomputable def accept [Fintype A] (p : Law A) (D : A → Bool) : ℝ :=
  avg p fun x ↦ if D x then 1 else 0

private lemma constant [Fintype A] (p : Law A) (c : ℝ) : avg p (fun _ ↦ c) = c := by
  rw [avg, ← sum_mul, p.total, one_mul]

private lemma diff [Fintype A] (p : Law A) (f g : A → ℝ) :
    avg p f - avg p g = avg p (fun x ↦ f x - g x) := by simp [avg, mul_sub, sum_sub_distrib]

private lemma abs_avg [Fintype A] (p : Law A) (f : A → ℝ) : |avg p f| ≤ avg p (fun x ↦ |f x|) := by
  simpa [avg, abs_mul, abs_of_nonneg (p.nonneg _)] using
    abs_sum_le_sum_abs (fun x ↦ p.mass x * f x) univ

private lemma mono [Fintype A] (p : Law A) {f g : A → ℝ} (h : ∀ x, f x ≤ g x) :
    avg p f ≤ avg p g := sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (h x) (p.nonneg x)

private lemma swap [Fintype A] [Fintype S] (p : Law A) (s : Law S) (f : A → S → ℝ) :
    avg p (fun x ↦ avg s (f x)) = avg s (fun i ↦ avg p (fun x ↦ f x i)) := by
  simp only [avg, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun i _ ↦ sum_congr rfl fun x _ ↦
    by ring

/-- **Pseudoentropy against a test class.** A *single* law has every atom at most $2^{-k}$
and passes every designated test within error $e$ of the actual law. Real $k$ is measured in
bits. The witness is not assumed statistically close on tests outside that class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14, pp. 277–278, defines pseudoentropy by indistinguishability from some
high-min-entropy variable. Here a test class replaces a time bound. -/
def Pseudo [Fintype A] (p : Law A) (tests : Set (A → Bool)) (k e : ℝ) : Prop :=
  ∃ w : Law A, (∀ a, w.mass a ≤ (2 : ℝ)^(-k)) ∧ ∀ D ∈ tests, |accept p D - accept w D| ≤ e

/-- **Acceptance with an independent hidden or visible seed.** At a given seed the real test
on the input is $x\mapsto D(s,E(x,s))$. The tag is hidden by taking $D$ independent of its
first argument. The seed law can be nonuniform but is independent of the input.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, keeps a uniform seed hidden. This experiment also permits nonuniform
seeds and tagged tests, with matching extraction hypotheses. -/
noncomputable def realTest [Fintype A] [Fintype S] (p : Law A) (seed : Law S) (E : A → S → B)
    (D : S → B → Bool) : ℝ := avg seed fun s ↦ accept p (fun x ↦ D s (E x s))

/-- **An independent ideal output.** Keep the specified seed law but replace the output by an
independent uniform symbol. A tagged test receives both; an untagged test ignores the seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, uses uniform output bits. Keeping the seed in the reference experiment
is the strong version considered here. -/
noncomputable def ideal [Fintype S] [Fintype B] [Nonempty B] (seed : Law S) (D : S → B → Bool) :=
  avg seed fun s ↦ accept (uniform B) (D s)

/-- **Hardwiring yields a supported deterministic seed.** For two finite input laws, at least
one positive-probability seed gives an input test whose absolute distinguishing advantage is
at least the advantage after averaging over independent seeds. The test is exactly the output
test composed with the extractor at that seed, not a new oracle for the input law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, asks for the output indistinguishability bound. The supported hardwired
witness for arbitrary finite seed laws is proved here. -/
theorem hardwire [Fintype A] [Fintype S] (p w : Law A) (seed : Law S) (E : A → S → B)
    (D : S → B → Bool) : ∃ s, 0 < seed.mass s ∧ |realTest p seed E D - realTest w seed E D| ≤
      |accept p (fun x ↦ D s (E x s)) - accept w (fun x ↦ D s (E x s))| := by
  classical
  let f s := accept p (fun x ↦ D s (E x s)) - accept w (fun x ↦ D s (E x s))
  let support := univ.filter (fun s ↦ 0 < seed.mass s)
  have hs : support.Nonempty := by
    by_contra! hn
    have hz s : seed.mass s = 0 := (le_of_not_gt fun h ↦
      (eq_empty_iff_forall_notMem.mp hn s) (mem_filter.mpr ⟨mem_univ s,h⟩)).antisymm (seed.nonneg s)
    simpa [hz] using seed.total
  obtain ⟨s, hmem, hbest⟩ := exists_max_image support (fun i ↦ |f i|) hs
  refine ⟨s, (mem_filter.mp hmem).2, ?_⟩
  rw [realTest, realTest, diff]; apply (abs_avg seed f).trans
  rw [← constant seed |f s|]; apply sum_le_sum; intro i _
  rcases (seed.nonneg i).eq_or_lt with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (hbest i (mem_filter.mpr ⟨mem_univ _,h⟩)) h.le

/-- **Extraction transfers through pseudoentropy.**
For finite input, seed and output alphabets, the output alphabet nonempty, supply a single capped
witness, test-class closure under supported seed fixing, and statistical extraction for capped
laws. The error of each eligible output test is at most the pseudoentropy error plus the
extraction error. Using all tests independent of the seed in the statistical hypothesis gives the
ordinary extractor case; using all seed-aware tests there gives the strong case.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§7.8, Problem 7.14(1), p. 278, asks for time $t-t'$ and error $e+d$ for uniform hidden seeds and
a time-$t'$ extractor. Here composition is a class hypothesis, not a free computational
operation, and the statistical bound must match the specified seed law. -/
theorem transfer [Fintype A] [Fintype B] [Nonempty B] [Fintype S] (p : Law A) (seed : Law S)
    (E : A → S → B) {inputs : Set (A → Bool)} {k e d : ℝ} (hp : Pseudo p inputs k e)
    (D : S → B → Bool) (closed : ∀ s, 0 < seed.mass s → (fun x ↦ D s (E x s)) ∈ inputs)
    (extracts : ∀ w : Law A, (∀ x, w.mass x ≤ (2 : ℝ)^(-k)) →
      |realTest w seed E D - ideal seed D| ≤ d) : |realTest p seed E D - ideal seed D| ≤ e+d := by
  obtain ⟨w,hw,hind⟩ := hp
  obtain ⟨s,hs,hgap⟩ := hardwire p w seed E D
  exact (abs_sub_le _ (realTest w seed E D) _).trans
    (add_le_add (hgap.trans (hind _ (closed s hs))) (extracts w hw))

/-- **The ordinary hidden-seed resource subtraction.**
For finite input alphabet and nonempty finite seed and output alphabets, with uniform seeds, pay
a supplied composition overhead for evaluating the extractor with a fixed seed before the output
test. Every test whose cost is at most $t-h$ is then covered, provided $h\le t$ and the declared
cost inequality holds. The statistical extractor hypothesis here concerns the hidden output
alone, not the pair consisting of seed and output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, asks for the budget $t-t'$ after an extractor of time $t'$. Here
abstract natural-valued costs and the seed-fixing cost inequality are supplied; this does not
establish that inequality for a particular circuit or machine model. -/
theorem hidden [Fintype A] [Fintype S] [Nonempty S] [Fintype B] [Nonempty B] (p : Law A)
    (E : A → S → B) (inputCost : (A → Bool) → ℕ) (outCost : (B → Bool) → ℕ) {t h : ℕ} (hh : h ≤ t)
    (cost : ∀ D s, inputCost (fun x ↦ D (E x s)) ≤ outCost D + h) {k e d : ℝ}
    (hp : Pseudo p {D | inputCost D ≤ t} k e)
    (he : ∀ w : Law A, (∀ x, w.mass x ≤ (2 : ℝ)^(-k)) → ∀ D : B → Bool,
      |realTest w (uniform S) E (fun _ ↦ D) - accept (uniform B) D| ≤ d) :
    ∀ D, outCost D ≤ t-h → |realTest p (uniform S) E (fun _ ↦ D) - accept (uniform B) D| ≤ e+d := by
  intro D hd; have hc s (_ : 0 < (uniform S).mass s) : inputCost (fun x ↦ D (E x s)) ≤ t := by
    have := cost D s; omega
  simpa only [ideal, constant] using transfer p (uniform S) E hp (fun _ ↦ D) hc
    (fun w hw ↦ by simpa only [ideal, constant] using he w hw D)

/-- **Joint law with a public row.** First sample the row with its marginal, then sample from
its normalized conditional table. On a null row the choice of conditional table is immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, has no public leakage variable. The finite joint experiment is
introduced here to state a conditional extension. -/
noncomputable def joint [Fintype L] [Fintype A] (leak : Law L) (p : L → Law A) : Law (L × A) where
  mass z := leak.mass z.1 * (p z.1).mass z.2
  nonneg z := mul_nonneg (leak.nonneg _) ((p z.1).nonneg _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, Law.total, mul_one]

private lemma row_accept [Fintype L] [Fintype A] (leak : Law L) (p : L → Law A) (D : L × A → Bool) :
    accept (joint leak p) D = avg leak (fun l ↦ accept (p l) (fun x ↦ D (l,x))) := by
  simp only [accept, avg, joint, Fintype.sum_prod_type, mul_assoc, mul_sum]

/-- **Public leakage and smoothing the witness.**
For finite leakage, input, seed and output alphabets, the output alphabet nonempty, the actual
law and the joint computational witness have the same leakage marginal. Only joint
indistinguishability is assumed; no hard input test may be chosen separately after inspecting
each row. Conditional witness laws may have excessive atoms, provided they are statistically
close to *some* capped law in each row. A single test sees the public row, seed and extracted
output. Against an independent uniform output its gap is at most the joint computational error
plus the marginal-weighted sum of the smoothing and strong-extraction errors. The statistical
bounds can vary by observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, asks for transfer from one unsmoothed witness without leakage. The
common-marginal, row-smoothed tagged statement is proved here. -/
theorem public_rows [Fintype L] [Fintype A] [Fintype S] [Fintype B] [Nonempty B]
    (leak : Law L) (p w : L → Law A) (seed : Law S) (E : L → A → S → B) (D : L → S → B → Bool)
    (inputs : Set (L × A → Bool)) {e : ℝ} {k smooth err : L → ℝ}
    (indist : ∀ H ∈ inputs, |accept (joint leak p) H - accept (joint leak w) H| ≤ e)
    (closed : ∀ s, 0 < seed.mass s → (fun z : L × A ↦ D z.1 s (E z.1 z.2 s)) ∈ inputs)
    (near : ∀ l, ∃ q : Law A, (∀ x, q.mass x ≤ (2 : ℝ)^(-(k l))) ∧
      ∀ H : A → Bool, |accept (w l) H - accept q H| ≤ smooth l)
    (hext : ∀ l (q : Law A), (∀ x, q.mass x ≤ (2 : ℝ)^(-(k l))) →
      |realTest q seed (E l) (D l) - ideal seed (D l)| ≤ err l) :
    |avg leak (fun l ↦ realTest (p l) seed (E l) (D l)) - avg leak (fun l ↦ ideal seed (D l))| ≤
      e + avg leak (fun l ↦ smooth l + err l) := by
  let F (z : L × A) s := (z.1, E z.1 z.2 s)
  let T s (z : L × B) := D z.1 s z.2
  have rows (m : L → Law A) : realTest (joint leak m) seed F T =
      avg leak (fun l ↦ realTest (m l) seed (E l) (D l)) := by
    simp only [realTest, row_accept, F, T]; rw [swap]
  obtain ⟨s, hs, h⟩ := hardwire (joint leak p) (joint leak w) seed F T
  have hw := h.trans (indist _ (closed s hs)); rw [rows, rows] at hw
  have per l : |realTest (w l) seed (E l) (D l) - ideal seed (D l)| ≤ smooth l + err l := by
    obtain ⟨q,hq,hd⟩ := near l
    exact transfer (w l) seed (E l) (inputs := Set.univ) ⟨q,hq,fun H _ ↦ hd H⟩ (D l)
      (fun _ _ ↦ Set.mem_univ _) (hext l)
  apply (abs_sub_le _ (avg leak fun l ↦ realTest (w l) seed (E l) (D l)) _).trans
  apply add_le_add hw; rw [diff]; exact (abs_avg leak _).trans (mono leak per)

private lemma range_accept [Fintype A] (p : Law A) (D : A → Bool) :
    0 ≤ accept p D ∧ accept p D ≤ 1 := by
  constructor
  · rw [← constant p 0]; exact mono p (fun x ↦ by split <;> norm_num)
  · rw [← constant p 1]; exact mono p (fun x ↦ by split <;> norm_num)

private lemma complement [Fintype A] (p : Law A) (D : A → Bool) :
    accept p (!D ·) = 1 - accept p D := by
  rw [← constant p 1, accept, accept, diff]; congr 1; funext x; cases D x <;> norm_num

/-- **Changing the seed law for a strong extractor.**
For a nonempty output alphabet, suppose a fixed witness law passes every tagged statistical test
with error $d$ at a nominal seed law. An independent actual seed law at TV distance $h$ then
costs at most $d+h$, not $d+2h$, even though the seed is visible on both sides. Truncating a test
on the seeds where its signed gap is negative uses the full statistical test hypothesis; such
truncation need not preserve an efficient test class.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 7.14(1), p. 278, asks about uniform hidden seeds only. The finite robustness estimate for
all tagged statistical tests is derived here. -/
theorem seed_change [Fintype A] [Fintype S] [Fintype B] [Nonempty B] (w : Law A)
    (nominal actual : Law S) (E : A → S → B) {d : ℝ}
    (stat : ∀ D, |realTest w nominal E D - ideal nominal D| ≤ d) (D : S → B → Bool) :
    |realTest w actual E D - ideal actual D| ≤ d +
      MathlibExt.Probability.MarkovMixing.tvDist actual.mass nominal.mass := by
  classical
  let gap (H : S → B → Bool) s := accept w (fun x ↦ H s (E x s)) - accept (uniform B) (H s)
  have calcGap (p : Law S) H : realTest w p E H - ideal p H = avg p (gap H) := diff ..
  have oneSide (H : S → B → Bool) : avg actual (gap H) ≤ d +
      MathlibExt.Probability.MarkovMixing.tvDist actual.mass nominal.mass := by
    let pos s := max (gap H s) 0
    let keep s b := if 0 ≤ gap H s then H s b else false
    have he s : gap keep s = pos s := by
      dsimp only [gap, keep, pos]; split_ifs with h
      · exact (max_eq_left h).symm
      · simp only [accept, Bool.false_eq_true, ↓reduceIte, constant, sub_zero]
        exact (max_eq_right (le_of_not_ge h)).symm
    have hb s : |pos s - 1/2| ≤ 1/2 := by
      have h₁ := range_accept w (fun x ↦ H s (E x s)); have h₂ := range_accept (uniform B) (H s)
      dsimp [pos, gap]; rw [abs_le]; constructor <;> grind
    have hs := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le
      actual.mass nominal.mass (fun s ↦ pos s - 1/2) hb
    change |avg actual _ - avg nominal _| ≤ _ at hs
    rw [← diff, ← diff, constant, constant] at hs
    have hnom := (abs_le.mp (stat keep)).2; rw [calcGap, funext he] at hnom
    apply (mono actual (fun s ↦ le_max_left (gap H s) 0)).trans
    change avg actual pos ≤ _; linarith [(abs_le.mp hs).2]
  rw [calcGap, abs_le]; refine ⟨?_, oneSide D⟩
  have h := oneSide (fun s b ↦ !D s b)
  have he s : gap (fun s b ↦ !D s b) s = 0 - gap D s := by
    dsimp only [gap]; rw [complement, complement]; ring
  rw [funext he, ← diff, constant] at h; linarith

end MathlibExt.InformationTheory.PseudoentropyExtraction
