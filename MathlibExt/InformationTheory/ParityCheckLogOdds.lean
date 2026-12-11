/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Local parity-check messages in log odds

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister uses natural log zero-to-one message ratios. The even-parity factor update multiplies
incoming hyperbolic-tangent biases, and the variable update sums incoming ratios in log form,
excluding the destination. The syndrome sign and degenerate mass cases are proved here. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.ParityCheckLogOdds

open Finset Real

variable {I : Type*} [DecidableEq I]

/-- **Parity-check sum-product message.**
Let $S$ be the other neighbors of a binary check, $p_i(0),p_i(1)$ their incoming masses, and
$s$ the observed syndrome. For proposed recipient bit $b$, sum over all subsets $T$ of neighbors
assigned one for which $|T|+b=s$ modulo two. A configuration contributes the product of its
incoming masses. Probability normalization is not required.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the sum-product update for a binary even-parity factor. The finite mass definition
for either prescribed syndrome is given here. -/
noncomputable def check (S : Finset I) (p : I → Bool → ℝ) (s b : Bool) : ℝ :=
  ∑ T ∈ S.powerset, if decide (Odd T.card) ^^ b = s then
    (∏ i ∈ T, p i true) * ∏ i ∈ S \ T, p i false else 0

/-- **Parity mass identities, including deterministic inputs.**
For any finite set $S$ of other neighbors, input masses $p_i$ and syndrome $s$, the sum of the
two outgoing masses is $\prod_i(p_i(0)+p_i(1))$. Their difference (zero minus one) is
$(-1)^s\prod_i(p_i(0)-p_i(1))$. These unnormalized identities allow zero masses and empty $S$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister expresses the even check update through a product of normalized biases. The two
unnormalized finite-sum identities for an arbitrary syndrome, including degenerate weights, are
proved here. -/
theorem mass_identities (S : Finset I) (p : I → Bool → ℝ) (s : Bool) :
    check S p s false + check S p s true = ∏ i ∈ S, (p i false + p i true) ∧
      check S p s false - check S p s true =
        (if s then -1 else 1) * ∏ i ∈ S, (p i false - p i true) := by
  constructor
  · simp only [check, ← sum_add_distrib, add_comm (p _ false) (p _ true), prod_add]
    apply sum_congr rfl
    intro T _
    cases s <;> by_cases h : Odd T.card <;> simp [h]
  · have hd i : p i false - p i true = (-1) * p i true + p i false := by ring
    simp only [check, ← sum_sub_distrib, hd, prod_add, mul_sum]
    apply sum_congr rfl
    intro T _
    rw [prod_mul_distrib, prod_const]
    by_cases h : Odd T.card
    · cases s <;> simp [h, h.neg_one_pow]
    · have he : Even T.card := (Nat.even_or_odd _).resolve_right h
      cases s <;> simp [h, he.neg_one_pow]

/-- **An empty check neighborhood.**
When the recipient is the only variable in the check, its bit must equal the observed syndrome.
Its message has mass one on that bit and zero on the opposite bit; no finite LLR is asserted.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister treats the local even-parity update. The two outgoing masses in the absence of any other
input are determined here without assuming finite log odds. -/
theorem empty_check (p : I → Bool → ℝ) (s b : Bool) :
    check ∅ p s b = if b = s then 1 else 0 := by simp [check]

/-- **Impossible incoming evidence.**
If one other neighbor in a check assigns zero mass to both letters, neither recipient bit has
any outgoing mass, for either observed syndrome. Thus these two outputs do not define odds.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the even-parity update in ratio form. The unnormalized zero-mass case is proved
here without dividing by a vanishing total. -/
theorem zero_pair (S : Finset I) (p : I → Bool → ℝ) {i : I} (hi : i ∈ S)
    (h₀ : p i false = 0) (h₁ : p i true = 0) (s b : Bool) : check S p s b = 0 := by
  obtain ⟨ha, hd⟩ := mass_identities S p s
  rw [prod_eq_zero hi (show p i false + p i true = 0 by simp [h₀, h₁])] at ha
  rw [prod_eq_zero hi (show p i false - p i true = 0 by simp [h₀, h₁]), mul_zero] at hd
  cases b <;> linarith

/-- **Normalized bias of a check message.**
For finitely many other neighbors let each incoming pair have nonnegative masses with positive
sum. With syndrome $s$, the outgoing difference divided by the outgoing sum equals $(-1)^s$
times the product of incoming normalized differences. Individual entries may vanish.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Pfister gives the product of incoming normalized biases for even parity. The signed expression
for either requested syndrome at positive total mass is proved here. -/
theorem check_bias (S : Finset I) (p : I → Bool → ℝ) (s : Bool)
    (hp : ∀ i ∈ S, 0 < p i false + p i true) :
    0 < check S p s false + check S p s true ∧
      (check S p s false - check S p s true) / (check S p s false + check S p s true) =
        (if s then -1 else 1) * ∏ i ∈ S, (p i false - p i true) / (p i false + p i true) := by
  obtain ⟨hs, hd⟩ := mass_identities S p s
  rw [hs, hd, prod_div_distrib, mul_div_assoc]
  exact ⟨prod_pos hp, rfl⟩

/-- **Log odds for a binary message.**
For strictly positive masses $m(0),m(1)$, use the natural logarithm $\ln(m(0)/m(1))$. The
numerical log-odds interpretation is only for positive pairs, not totalized division at zero.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 27 uses the natural logarithm of the zero-to-one mass ratio. This formalization
distinguishes that finite-real quantity from cases with impossible evidence. -/
noncomputable def logOdds (m : Bool → ℝ) := Real.log (m false / m true)

private lemma bias_log (m : Bool → ℝ) (hp : ∀ b, 0 < m b) :
    Real.tanh (logOdds m / 2) = (m false - m true) / (m false + m true) := by
  let a := m false
  let b := m true
  let x := (a - b) / (a + b)
  have ha : 0 < a := hp false
  have hb : 0 < b := hp true
  have hx : x ∈ Set.Ioo (-1) 1 := by
    constructor
    · apply (lt_div_iff₀ (add_pos ha hb)).mpr; linarith
    · apply (div_lt_iff₀ (add_pos ha hb)).mpr; linarith
  have hr : (1 + x) / (1 - x) = a / b := by
    apply (div_eq_div_iff (show 1 - x ≠ 0 by linarith [hx.2]) hb.ne').mpr
    dsimp [x]; field_simp [(add_pos ha hb).ne']; ring
  have he := Real.artanh_eq_half_log (Set.Ioo_subset_Icc_self hx)
  rw [hr] at he
  have hh : logOdds m / 2 = Real.artanh x := by rw [he]; unfold logOdds; dsimp [a, b]; ring
  rw [hh]; exact Real.tanh_artanh hx

private lemma check_pos (S : Finset I) (hn : S.Nonempty) (p : I → Bool → ℝ)
    (hp : ∀ i ∈ S, ∀ b, 0 < p i b) (s b : Bool) : 0 < check S p s b := by
  obtain ⟨i, hi⟩ := hn
  let T : Finset I := if s = b then ∅ else {i}
  have hT : T ⊆ S := by by_cases h : s = b <;> simp [T, h, hi]
  have hpar : decide (Odd T.card) ^^ b = s := by cases s <;> cases b <;> simp [T]
  have hterm (U : Finset I) (hu : U ∈ S.powerset) :
      0 < (∏ j ∈ U, p j true) * ∏ j ∈ S \ U, p j false :=
    mul_pos (prod_pos fun j hj ↦ hp j (mem_powerset.mp hu hj) _)
      (prod_pos fun j hj ↦ hp j (mem_sdiff.mp hj).1 _)
  unfold check
  apply sum_pos' (fun U hu ↦ by split <;> first | exact (hterm U hu).le | rfl)
  exact ⟨T, mem_powerset.mpr hT, by rw [ite_eq_left hpar]; exact hterm T (mem_powerset.mpr hT)⟩

/-- **Check-to-variable LLR.**
For a check with a nonempty finite set $S$ of other neighbors and strictly positive binary
incoming masses, write $L_i=\ln(p_i(0)/p_i(1))$. Given syndrome $s$, the exact outgoing
log odds is $2\operatorname{artanh}((-1)^s\prod_{i\in S}\tanh(L_i/2))$. No independence of
messages elsewhere in a code graph is asserted.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 30 states the even-parity check update in the hyperbolic tangent and inverse hyperbolic
tangent convention. The syndrome sign and conditions ensuring the inverse hyperbolic tangent
expression is finite are established here. -/
theorem check_llr (S : Finset I) (hS : S.Nonempty) (p : I → Bool → ℝ) (s : Bool)
    (hp : ∀ i ∈ S, ∀ b, 0 < p i b) :
    logOdds (check S p s) = 2 * Real.artanh
      ((if s then -1 else 1 : ℝ) * ∏ i ∈ S, Real.tanh (logOdds (p i) / 2)) := by
  have h := (check_bias S p s (fun i hi ↦ add_pos (hp i hi _) (hp i hi _))).2
  rw [← bias_log _ (check_pos S hS p hp s)] at h
  rw [prod_congr rfl (fun i hi ↦ bias_log (p i) (hp i hi)), ← h, Real.artanh_tanh]; ring

/-- **Variable-to-check message.**
Given the finite set of adjacent checks $S$, recipient $j$, local likelihoods $a_b$, and
incoming masses $m_i(b)$, the outgoing mass for bit $b$ is $a_b\prod_{i\in S\setminus\{j\}}m_i(b)$.
The recipient's own message is never used.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 28 forms a variable-to-factor product using inputs other than the recipient. The
representation with a separate local likelihood and the chosen finite index set is defined here.
-/
noncomputable def variableMass (S : Finset I) (j : I) (a : Bool → ℝ) (m : I → Bool → ℝ)
    (b : Bool) := a b * ∏ i ∈ S.erase j, m i b

/-- **Variable-to-check LLR.**
For a finite neighborhood, positive local likelihoods, and positive incoming pairs at every
check except the recipient, the outgoing log odds equals the local likelihood log odds plus
the sum of the other checks' log odds. The recipient's pair need not be positive.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003).
The statement and proof here are this formalization's own.

Independent support: H. D. Pfister, [*Introduction to LDPC Codes and Factor Graphs*](https://pfister.ee.duke.edu/courses/ece590_ecc/ldpc_slides.pdf#page=72), Duke University, Spring 2022, Message Passing, slides 27–30.
Slide 28 gives the sum of incoming log ratios at a variable node, excluding the recipient.
Separating out the unary likelihood and deriving the identity for the given positive masses are
done here. -/
theorem variable_llr (S : Finset I) (j : I) (a : Bool → ℝ) (m : I → Bool → ℝ)
    (ha : ∀ b, 0 < a b) (hm : ∀ i ∈ S.erase j, ∀ b, 0 < m i b) :
    logOdds (variableMass S j a m) = logOdds a + ∑ i ∈ S.erase j, logOdds (m i) := by
  have hprod b : 0 < ∏ i ∈ S.erase j, m i b := prod_pos fun i hi ↦ hm i hi b
  simp only [logOdds, variableMass, Real.log_div (mul_pos (ha _) (hprod _)).ne'
    (mul_pos (ha _) (hprod _)).ne', Real.log_mul (ha _).ne' (hprod _).ne',
    Real.log_prod (fun i hi ↦ (hm i hi _).ne'), Real.log_div (ha _).ne' (ha _).ne']
  rw [sum_congr rfl (fun i hi ↦ Real.log_div (hm i hi false).ne' (hm i hi true).ne'),
    sum_sub_distrib]
  ring

end MathlibExt.InformationTheory.ParityCheckLogOdds
