/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a preimage by predicting coordinates of a codeword

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Lemma 24.3.7, Algorithm 24.3.1 and equation (24.1), pp. 469–470.
GRS proves a hard-core predicate for a padded one-way permutation using efficient list decoding;
its proof gets inversion probability at least ε. Here the stronger finite lower bound ε/(1/2−ε)
uses injective verification. The verifier compares the candidate’s forward image with the given
image, as required by the proof (not with the predicted word as printed on line 4). The family
statement assumes admissibility and hardness, rather than proving one-wayness or efficient
evaluation. -/

public section

namespace Complexity.ListPredicate

open Finset

variable {X Y : Type*} {n : ℕ}

/-- **Permutation with the index preserved.**
For a permutation $f$ and a public index among $n$ coordinates, apply $f$ to the message
and keep the index. In particular $n=2^t$ represents a padding of $t$ bits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definition 24.3.5 and Lemma 24.3.7, p. 469; here the binary padding is represented by a finite index. -/
@[expose] def padded (f : Equiv.Perm X) (n : ℕ) : Equiv.Perm (X × Fin n) :=
  f.prodCongr (Equiv.refl _)

/-- **Encoded-bit predicate.**
For a binary encoder $E$ of length $n$, the predicate on a message-index pair returns that
coordinate of the message's codeword. No run-time hypothesis on the encoder is imposed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Lemma 24.3.7, p. 469; this is the source predicate with a general finite index type `Fin n`. -/
@[expose] def bit (E : X → Fin n → Bool) (z : X × Fin n) := E z.1 z.2

/-- **Predicted codeword at a target image.**
Query a bit predictor $A$ on the fixed image $y$ at every coordinate of a length-$n$ word.
Tabulate the answers before decoding. This is a prediction on $(y,i)$, not on a preimage.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Algorithm 24.3.1, p. 470, line 1; here the calls are represented by a vector of all answers. -/
@[expose] def word (A : Y × Fin n → Bool) (y : Y) : Vector Bool n := Vector.ofFn fun i ↦ A (y, i)

private def scan [DecidableEq Y] (f : X → Y) (y : Y) : List X → Option X × ℕ
  | [] => (none, 0)
  | x :: xs => if f x = y then (some x, 1) else let (v, k) := scan f y xs; (v, k + 1)

private lemma scan_spec [DecidableEq Y] (f : X → Y) (y : Y) (xs : List X) :
    (∀ x, (scan f y xs).1 = some x → x ∈ xs ∧ f x = y) ∧
    ((scan f y xs).1 = none ↔ ∀ x ∈ xs, f x ≠ y) ∧ (scan f y xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons a xs ih =>
    by_cases h : f a = y
    · simp [scan, h]
    · simp only [scan, ite_eq_right h, List.mem_cons, List.length_cons, Nat.add_le_add_iff_right]
      exact ⟨fun x hx ↦ ⟨Or.inr (ih.1 x hx).1, (ih.1 x hx).2⟩,
        ih.2.1.trans ⟨fun H x hx ↦ hx.elim (fun e ↦ e ▸ h) (H x), fun H x hx ↦ H x (Or.inr hx)⟩,
        ih.2.2⟩

/-- **Verified list inverter.**
Given the forward map $f$, predictor $A$, and decoder $D$, decode the predicted word at $y$
then scan its list until a candidate maps to $y$. Return an optional preimage and the number
of checks performed. No inverse of $f$ is used and no candidate is returned on failure.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Algorithm 24.3.1, p. 470;
line 4 prints a comparison with the predicted word $y$. Here the candidate is checked against the
input image $w$, as required by the proof. -/
def invert [DecidableEq Y] (f : X → Y) (A : Y × Fin n → Bool) (D : (Fin n → Bool) → List X)
    (y : Y) : Option X × ℕ := scan f y (D (word A y).get)

/-- **Verification, failure, and check count.**
For any $f$, decoder, predictor and target, the inverter returns only candidates mapping to
the target. Failure means the decoder's list contains no preimage. The scan checks at most
the list length; it need not trust extra candidates from the decoder.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Algorithm 24.3.1, p. 470; these finite scan specifications refine the verification step, not its polynomial-time claim. -/
theorem invert_spec [DecidableEq Y] (f : X → Y) (A : Y × Fin n → Bool) (D : (Fin n → Bool) → List X)
    (y : Y) : (∀ x, (invert f A D y).1 = some x → x ∈ D (word A y).get ∧ f x = y) ∧
    ((invert f A D y).1 = none ↔ ∀ x ∈ D (word A y).get, f x ≠ y) ∧
    (invert f A D y).2 ≤ (D (word A y).get).length := scan_spec f y _

/-- **List membership suffices for exact inversion.**
If $f$ is injective, the verified result on $f(x)$ equals $x$ exactly when $x$ occurs in
the returned decoder list. In particular its position among spurious candidates is irrelevant.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Lemma 24.3.7, p. 470; the source uses permutations, while injectivity suffices for this equivalence. -/
theorem invert_iff [DecidableEq Y] (f : X → Y) (hf : Function.Injective f) (A : Y × Fin n → Bool)
    (D : (Fin n → Bool) → List X) (x : X) :
    (invert f A D (f x)).1 = some x ↔ x ∈ D (word A (f x)).get := by
  have H := invert_spec f A D (f x)
  refine ⟨fun h ↦ (H.1 x h).1, fun hx ↦ ?_⟩
  cases h : (invert f A D (f x)).1 with
  | none => exact ((H.2.1.mp h x hx) rfl).elim
  | some v => exact congrArg some (hf (H.1 v h).2)

/-- **Decoder contract at a relative radius.**
For every received word, require the decoder list to have length at most $L$ and to contain
every message at Hamming distance at most $\rho n$ from that word. The boundary is included.
This is a contract on a supplied function, not an existence or efficiency assumption proved here.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definition 24.3.6, p. 469; these are its finite coverage and size clauses without running-time conditions. -/
abbrev Covers (E : X → Fin n → Bool) (D : (Fin n → Bool) → List X) (ρ : ℝ) (L : ℕ) :=
  ∀ u, (D u).length ≤ L ∧ ∀ x, (hammingDist (E x) u : ℝ) ≤ ρ * n → x ∈ D u

/-- **Prediction accuracy on one input.**
For message $x$, compare all $n>0$ predicted bits on $f(x)$ to the actual codeword. Its
accuracy is the fraction of matching coordinates under the uniform index law.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Lemma 24.3.7, pp. 469–470; this is the conditional success probability used to define the good inputs. -/
@[expose] noncomputable def accuracy (E : X → Fin n → Bool) (f : X → Y) (A : Y × Fin n → Bool)
    (x : X) : ℝ := ((univ.filter fun i ↦ A (f x, i) = E x i).card : ℝ) / n

private lemma read_eq (A : Y × Fin n → Bool) (y : Y) (i : Fin n) : (word A y).get i = A (y, i) :=
  Vector.getElem_ofFn i.isLt

private lemma complementary (E : X → Fin n → Bool) (f : X → Y) (A : Y × Fin n → Bool) (x : X) :
    accuracy E f A x * n + hammingDist (E x) (word A (f x)).get = n := by
  let P (i : Fin n) := A (f x, i) = E x i
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) P
  have hd : (univ.filter (fun i ↦ ¬ P i)).card = hammingDist (E x) (word A (f x)).get := by
    unfold hammingDist; simp only [read_eq, P, eq_comm]
  by_cases hn : n = 0
  · subst n; simp [accuracy, hammingDist]
  · rw [accuracy, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]
    rw [hd, card_univ, Fintype.card_fin] at h; exact_mod_cast h

/-- **Pointwise recovery at the agreement cutoff.**
Let the supplied decoder cover the closed radius $1-\theta$, let $f$ be injective, and
suppose $n>0$. An input with coordinate accuracy at least $\theta$ is recovered with at
most $L$ forward checks. The bound counts those checks only, not internal decoder work.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Algorithm 24.3.1 and Lemma 24.3.7, p. 470; here an arbitrary closed agreement threshold replaces $1/2+\varepsilon$. -/
theorem recover [DecidableEq Y] (E : X → Fin n → Bool) (f : X → Y) (hf : Function.Injective f)
    (A : Y × Fin n → Bool) (D : (Fin n → Bool) → List X) {θ : ℝ} {L : ℕ} (hc : Covers E D (1 - θ) L)
    (x : X) (hx : θ ≤ accuracy E f A x) :
    (invert f A D (f x)).1 = some x ∧ (invert f A D (f x)).2 ≤ L := by
  refine ⟨(invert_iff f hf A D x).mpr ((hc _).2 x ?_), (invert_spec f A D _).2.2.trans (hc _).1⟩
  nlinarith only [complementary E f A x, mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg n)]

private lemma accuracy_le_one (E : X → Fin n → Bool) (f : X → Y) (A : Y × Fin n → Bool) (x : X) :
    accuracy E f A x ≤ 1 := by
  by_cases hn : n = 0
  · simp [accuracy, hn]
  · rw [accuracy, div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)), one_mul]
    exact_mod_cast (card_le_univ (univ.filter fun i ↦ A (f x, i) = E x i)).trans_eq
      (Fintype.card_fin n)

private lemma split_bound [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hn : ∑ x, w x = 1)
    (a : X → ℝ) (ha : ∀ x, a x ≤ 1) (P : X → Prop) [DecidablePred P] {θ : ℝ}
    (hP : ∀ x, ¬P x → a x ≤ θ) : ∑ x, w x * a x ≤ θ + (1 - θ) * ∑ x, if P x then w x else 0 := by
  have e : θ = ∑ i, θ * w i := by rw [← mul_sum, hn, mul_one]
  conv_rhs => lhs; rw [e]
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum; intro x _; split_ifs with hx
  · nlinarith only [mul_le_mul_of_nonneg_left (ha x) (hw x)]
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hP x hx) (hw x)

/-- **Weighted prediction versus verified inversion.**
For an injective map and a decoder covering radius $1-\theta$, let $a$ be mean prediction
accuracy and $p$ the mass recovered by verification. For every normalized message law,
$a\le\theta+(1-\theta)p$. For $\theta<1$ the gap is divided by $1-\theta$, not by the list size.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, inequality (24.1), p. 470;
the book estimates the uniform good fraction by the additive gap. Here retaining the bad-set mass
sharpens the bound and permits nonuniform weights. -/
theorem weighted [Fintype X] [DecidableEq X] [DecidableEq Y] (E : X → Fin n → Bool) (f : X → Y)
    (hf : Function.Injective f) (A : Y × Fin n → Bool) (D : (Fin n → Bool) → List X)
    {θ : ℝ} {L : ℕ} (hc : Covers E D (1 - θ) L) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hn : ∑ x, w x = 1) : ∑ x, w x * accuracy E f A x ≤
      θ + (1 - θ) * ∑ x, if (invert f A D (f x)).1 = some x then w x else 0 := by
  apply split_bound w hw hn _ (accuracy_le_one E f A) _
  exact fun x hx ↦ le_of_not_ge fun H ↦ hx (recover E f hf A D hc x H).1

/-- **Success of the encoded-bit predictor on padded images.**
Choose an image and index uniformly. Count the pairs where the prediction agrees with the
encoded predicate pulled back along the padded permutation. The inverse occurs only in the
correctness criterion, not in the predictor or in the inversion algorithm.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definitions 24.3.2 and 24.3.4, pp. 468–469, and Lemma 24.3.7, p. 469; this finite fraction is the success quantity compared with their non-strict hardness ceiling. -/
@[expose] noncomputable def predicted [Fintype X] (E : X → Fin n → Bool) (f : Equiv.Perm X)
    (A : X × Fin n → Bool) : ℝ :=
  ((univ.filter fun z ↦ A z = bit E ((padded f n).symm z)).card : ℝ) / (Fintype.card X * n)

private lemma predicted_eq [Fintype X] (E : X → Fin n → Bool) (f : Equiv.Perm X)
    (A : X × Fin n → Bool) : predicted E f A = ∑ x, (1 / (Fintype.card X : ℝ)) *
      accuracy E f A x := by
  let g (z : X × Fin n) : ℝ := if A z = bit E ((padded f n).symm z) then 1 else 0
  have he := Equiv.sum_comp (padded f n) g
  have hc : ∑ z, g z = ((univ.filter fun z ↦ A z = bit E ((padded f n).symm z)).card : ℝ) :=
    sum_boole _ _
  rw [predicted, ← hc, ← he, Fintype.sum_prod_type]
  have pair (x : X) (i : Fin n) : g (padded f n (x, i)) =
      (if A (f x, i) = E x i then (1 : ℝ) else 0) := by
    simp only [g, Equiv.symm_apply_apply]; rfl
  simp only [pair, sum_boole, accuracy, ← mul_sum, ← sum_div]; ring

/-- **Uniform mass of messages meeting the coordinate cutoff.**
For a nonempty finite message set and an agreement threshold $\theta<1$, a padded predictor
of accuracy $a$ has at least a fraction $(a-\theta)/(1-\theta)$ of messages with row accuracy
at least $\theta$. No decoder is needed for this step.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, (24.1), p. 470; the source gives an additive lower bound for its good rows. Here the complementary mass gives a denominator $1-\theta$ at any cutoff below one. -/
theorem good_fraction [Fintype X] [Nonempty X] (E : X → Fin n → Bool) (f : Equiv.Perm X)
    (A : X × Fin n → Bool) {θ : ℝ} (ht : θ < 1) : (predicted E f A - θ) / (1 - θ) ≤
      ((univ.filter fun x ↦ θ ≤ accuracy E f A x).card : ℝ) / Fintype.card X := by
  let w (_ : X) : ℝ := 1 / Fintype.card X
  have hn : ∑ x, w x = 1 := by simp [w, Fintype.card_ne_zero, one_div]
  have hh := split_bound w (fun _ ↦ by dsimp [w]; positivity) hn _ (accuracy_le_one E f A)
    (fun x ↦ θ ≤ accuracy E f A x) (fun _ h ↦ le_of_not_ge h)
  rw [predicted_eq, div_le_iff₀ (sub_pos.mpr ht)]
  simpa [w, sum_ite, sub_le_iff_le_add, div_eq_mul_inv, mul_comm, mul_left_comm, add_comm] using hh

/-- **Probability of inverting a uniform image.**
For a permutation $f$ and an optional-answer procedure $B$, count the uniform images $y$
where $B(y)$ returns the unique preimage. Returning no answer counts as failure.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definitions 24.3.2–24.3.3, p. 468; here success is a fixed-size image fraction, not a condition on polynomial-time families. -/
@[expose] noncomputable def inverted [Fintype X] [DecidableEq X] (f : Equiv.Perm X)
    (B : X → Option X) : ℝ := ((univ.filter fun y ↦ B y = some (f.symm y)).card : ℝ) /
      Fintype.card X

private lemma inverted_eq [Fintype X] [DecidableEq X] (f : Equiv.Perm X) (B : X → Option X) :
    inverted f B = ∑ x, if B (f x) = some x then 1 / (Fintype.card X : ℝ) else 0 := by
  let g (y : X) : ℝ := if B y = some (f.symm y) then 1 else 0
  have hc : ∑ y, g y = ((univ.filter fun y ↦ B y = some (f.symm y)).card : ℝ) := sum_boole _ _
  rw [inverted, ← hc, ← Equiv.sum_comp f g, sum_div]; apply sum_congr rfl
  intro x _; by_cases h : B (f x) = some x <;> simp [g, h]

/-- **Fixed-length transfer of an inversion ceiling.**
On nonempty finite messages a decoder covering radius $1-\theta$ and a predictor give a
specific verified inverter. If its uniform success is at most $p$ and $\theta\le1$, uniform
prediction on padded images succeeds with probability at most $\theta+(1-\theta)p$.
A bound on every admissible inverter applies if the constructed one is admissible.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definition 24.3.2(3), p. 468,
and Lemma 24.3.7, pp. 469–470; their hardness condition is success at most the ceiling eventually
for every polynomial-time algorithm. Here the sharper implication is only at a fixed size. -/
theorem ceiling_transfer [Fintype X] [Nonempty X] [DecidableEq X] (E : X → Fin n → Bool)
    (f : Equiv.Perm X) (A : X × Fin n → Bool) (D : (Fin n → Bool) → List X) {θ p : ℝ} {L : ℕ}
    (hc : Covers E D (1 - θ) L) (hθ : θ ≤ 1)
    (hp : inverted f (fun y ↦ (invert f A D y).1) ≤ p) : predicted E f A ≤ θ + (1 - θ) * p := by
  have hn : ∑ _x : X, 1 / (Fintype.card X : ℝ) = 1 := by
    simp [Fintype.card_ne_zero, one_div]
  rw [predicted_eq]; apply (weighted E f f.injective A D hc _ (fun _ ↦ by positivity) hn).trans
  apply add_le_add_right _ _; apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hθ)
  rwa [inverted_eq] at hp

/-- **Strict prediction advantage yields verified inversion.**
Suppose the decoder covers radius $1/2-\varepsilon$ for $0<\varepsilon<1/2$. If the padded
predictor beats $1/2+2\varepsilon$ strictly, the inverter succeeds on more than
$\varepsilon/(1/2-\varepsilon)$ of uniform images. The message set is finite and nonempty.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Lemma 24.3.7 and (24.1), pp. 469–470;
the book obtains at least $\varepsilon$ on uniform messages. Here violating the inclusive
prediction ceiling gives a strict, larger finite lower bound. -/
theorem advantage [Fintype X] [Nonempty X] [DecidableEq X] (E : X → Fin n → Bool)
    (f : Equiv.Perm X) (A : X × Fin n → Bool) (D : (Fin n → Bool) → List X) {ε : ℝ} {L : ℕ}
    (he : ε ∈ Set.Ioo 0 (1 / 2 : ℝ)) (hc : Covers E D (1 / 2 - ε) L)
    (ha : 1 / 2 + 2 * ε < predicted E f A) :
    ε / (1 / 2 - ε) < inverted f (fun y ↦ (invert f A D y).1) := by
  have hh : 1 - (1 / 2 + ε) = 1 / 2 - ε := by ring
  rw [← hh] at hc
  have ht := ceiling_transfer E f A D hc (by linarith [he.2]) le_rfl
  rw [div_lt_iff₀ (sub_pos.mpr he.2)]; linarith

/-- **Discrete bound on the number of good messages.**
Fix a positive cutoff $m$ in hits. If $g$ of the $N$ messages reach it, there are at most
$(m-1)N+(n-m+1)g$ correctly predicted pairs among all $Nn$. This inequality can be solved
for the least number of good messages even when the real-valued cutoff lies between hits.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, (24.1), p. 470; the proof counts good messages by averaging. The integer bound using at most $m-1$ hits on every bad message is derived here. -/
theorem good_count [Fintype X] (E : X → Fin n → Bool) (f : X → Y) (A : Y × Fin n → Bool)
    (m : ℕ) (hm : 0 < m) :
    let hits (x : X) := (univ.filter fun i ↦ A (f x, i) = E x i).card
    (univ.filter fun z : X × Fin n ↦ A (f z.1, z.2) = E z.1 z.2).card ≤
      (m - 1) * Fintype.card X + (n - (m - 1)) * (univ.filter (fun x ↦ m ≤ hits x)).card := by
  intro hits
  have he : (univ.filter fun z : X × Fin n ↦ A (f z.1, z.2) = E z.1 z.2).card = ∑ x, hits x := by
    rw [card_filter, Fintype.sum_prod_type]; simp only [hits, sum_boole, Nat.cast_id]
  rw [he]
  calc
    _ ≤ ∑ x, ((m - 1) + (n - (m - 1)) * (if m ≤ hits x then 1 else 0)) := by
      apply sum_le_sum; intro x _; split_ifs with h
      · have hi : hits x ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
        simp only [mul_one]; omega
      · simp only [mul_zero, add_zero]; omega
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_boole]; simp [mul_comm]

/-- **Eventual hardness relative to reduction-closed algorithm classes.**
At each message length $k$, use $2^k$ messages and $2^{t(k)}$ coordinates. Assume
$0\le\varepsilon(k)\le1/2$ and that each decoder $D_k$ returns lists of at most $L(k)$ messages
containing every message whose codeword is within Hamming distance $(1/2-\varepsilon(k))\,2^{t(k)}$
of the received word; the verified inverters are built from these decoders. Suppose every
allowed predictor family produces an allowed verified inverter family, and every allowed
inverter eventually succeeds with probability at most $\varepsilon(k)$. Each allowed
predictor then eventually succeeds with probability at most $1/2+2\varepsilon(k)$. The
starting length can depend on the family. Neither closure for polynomial time nor efficient
evaluation of the predicate is asserted.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §24.3, Definitions 24.3.2–24.3.4 and Lemma 24.3.7, pp. 468–470;
the source uses polynomial time. Here admissibility, closure, and the eventual inversion ceiling
are explicit hypotheses. -/
theorem family_transfer (t L : ℕ → ℕ) (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Set.Icc 0 (1 / 2 : ℝ))
    (E : ∀ k, Fin (2 ^ k) → Fin (2 ^ t k) → Bool) (f : ∀ k, Equiv.Perm (Fin (2 ^ k)))
    (D : ∀ k, (Fin (2 ^ t k) → Bool) → List (Fin (2 ^ k)))
    (hc : ∀ k, Covers (E k) (D k) (1 / 2 - ε k) (L k))
    (P : (∀ k, Fin (2 ^ k) × Fin (2 ^ t k) → Bool) → Prop)
    (Q : (∀ k, Fin (2 ^ k) → Option (Fin (2 ^ k))) → Prop)
    (closed : ∀ A, P A → Q (fun k y ↦ (invert (f k) (A k) (D k) y).1))
    (hard : ∀ B, Q B → ∃ k₀, ∀ k ≥ k₀, inverted (f k) (B k) ≤ ε k) :
    ∀ A, P A → ∃ k₀, ∀ k ≥ k₀, predicted (E k) (f k) (A k) ≤ 1 / 2 + 2 * ε k := by
  intro A hA
  obtain ⟨k₀, h⟩ := hard _ (closed A hA)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have hr : 1 - (1 / 2 + ε k) = 1 / 2 - ε k := by ring
  have ht := ceiling_transfer (E k) (f k) (A k) (D k) (hr.symm ▸ hc k)
    (by linarith [(hε k).2]) (h k hk)
  nlinarith [(hε k).1, sq_nonneg (ε k)]

end Complexity.ListPredicate
