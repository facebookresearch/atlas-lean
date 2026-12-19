/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Conditional bit bounds and decision simulation

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, unpredictable-bit sources, p. 170;
§6.3.1, Theorem 6.29, pp. 189–191. The source constructs a polynomial-time BPP simulation for
constant unpredictability. Here a supplied extractor gives a finite conditional-error guarantee;
repeating the block vote proves an explicit exponential error bound, not the source’s construction
or runtime. -/

public section

namespace InformationTheory.UnpredictableBlock

open Finset

private abbrev Bits (l : ℕ) := Fin l → Bool
private abbrev Kernel := List Bool → ℝ

/-- **Unpredictability after a binary history.**
A kernel supplies the probability of the next bit being true for each chronological prefix.
Its value must lie between $\delta$ and $1-\delta$, with $\delta>0$. Only the finitely many
levels used for the requested string contribute.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Unpredictable-Bit Sources, p. 170; the source constrains conditional bit probabilities, represented here by a branching kernel on prefixes. -/
abbrev Unpredictable (p : List Bool → ℝ) (δ : ℝ) := 0 < δ ∧ ∀ h, p h ∈ Set.Icc δ (1 - δ)

/-- **Cylinder mass from a given prefix.**
`mass p h u` is the probability of the next bits being exactly the list $u$, beginning at
history $h$. Each bit updates the full history; the input is not an independent-bit law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, p. 170; the source bounds a single conditioned bit. This path product defines the finite joint and conditional masses used here. -/
@[expose] noncomputable def mass (p : List Bool → ℝ) (h : List Bool) : List Bool → ℝ
  | [] => 1
  | b :: u => (if b then p h else 1 - p h) * mass p (h ++ [b]) u

private lemma join (p : Kernel) (h u v : List Bool) :
    mass p h (u ++ v) = mass p h u * mass p (h ++ u) v := by
  induction u generalizing h with
  | nil => simp [mass]
  | cons b u ih => simp [mass, ih, mul_assoc]

private lemma bounds {p : Kernel} {δ : ℝ} (hp : Unpredictable p δ) (h u : List Bool) :
    0 < mass p h u ∧ mass p h u ≤ (1 - δ) ^ u.length := by
  induction u generalizing h with
  | nil => simp [mass]
  | cons b u ih =>
    have H := hp.2 h
    have hc : 0 < (if b then p h else 1 - p h) ∧ (if b then p h else 1 - p h) ≤ 1 - δ := by
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> constructor <;>
        linarith [H.1, H.2, hp.1]
    have ht := ih (h ++ [b]); rw [mass, List.length_cons, pow_succ']
    exact ⟨mul_pos hc.1 ht.1, mul_le_mul hc.2 ht.2 ht.1.le (hc.1.le.trans hc.2)⟩

private lemma peel {α : Type*} [Fintype α] {n : ℕ} (g : (Fin (n + 1) → α) → ℝ) :
    ∑ w, g w = ∑ a, ∑ v, g (Fin.cons a v) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ α)) g, Fintype.sum_prod_type]
  rfl

private lemma total (p : Kernel) (h : List Bool) (l : ℕ) :
    ∑ w : Bits l, mass p h (List.ofFn w) = 1 := by
  induction l generalizing h with
  | zero => simp [mass]
  | succ l ih =>
    rw [peel]; simp only [List.ofFn_cons, mass, ← mul_sum, ih, mul_one, Fintype.sum_bool]; simp

/-- **Conditional law of any contiguous block.**
For a $\delta$-unpredictable bit kernel and every history $h$, the next $\ell$ bits have total
probability one. The ratio of the extended cylinder to the prefix cylinder equals the block mass
and is at most $(1-\delta)^\ell$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, after Definition 6.26, p. 189
and before Theorem 6.29, p. 191; the stated block entropy is $\ell\log_2(1/(1-\delta))$. Here its
atom bound is proved from the bit kernel at every prefix. -/
theorem conditional_block {p : List Bool → ℝ} {δ : ℝ} (hp : Unpredictable p δ) (h : List Bool)
    (l : ℕ) : (∑ w : Fin l → Bool, mass p h (List.ofFn w)) = 1 ∧ ∀ w : Fin l → Bool,
    mass p [] (h ++ List.ofFn w) / mass p [] h = mass p h (List.ofFn w) ∧
    mass p h (List.ofFn w) ≤ (1 - δ) ^ l := by
  refine ⟨total p h l, fun w ↦ ⟨?_, by simpa using (bounds hp h (List.ofFn w)).2⟩⟩
  rw [join, List.nil_append, mul_div_cancel_left₀ _ (bounds hp [] h).1.ne']

/-- **Finite source laws allow a prefix-kernel representation.**
Let $C(h)$ be the probability of a cylinder in a length-$n$ bit source: the root has mass
one and each internal mass is the sum of its children. Bounds on the true child in units of
its parent's mass suffice. For $0<\delta\le1/2$ there is a kernel reproducing every cylinder
through depth $n$; choices after the horizon are immaterial.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.1, Unpredictable-Bit Sources, p. 170; the book bounds the next bit conditioned on a prefix. Here the finite, division-free cylinder hypotheses are converted to transition probabilities. -/
theorem of_cylinders (n : ℕ) (C : List Bool → ℝ) {δ : ℝ} (hd : δ ∈ Set.Ioc 0 (1 / 2 : ℝ))
    (hroot : C [] = 1) (hn : ∀ h, h.length ≤ n → 0 ≤ C h)
    (split : ∀ h, h.length < n → C (h ++ [false]) + C (h ++ [true]) = C h)
    (range : ∀ h, h.length < n → C (h ++ [true]) ∈ Set.Icc (δ * C h) ((1 - δ) * C h)) :
    ∃ p : List Bool → ℝ, Unpredictable p δ ∧ ∀ u, u.length ≤ n → mass p [] u = C u := by
  let p (h : List Bool) := if h.length < n ∧ 0 < C h then C (h ++ [true]) / C h else 1 / 2
  have hp : Unpredictable p δ := by
    refine ⟨hd.1, fun h ↦ ?_⟩; dsimp [p]; split_ifs with H
    · exact ⟨(le_div_iff₀ H.2).mpr (range h H.1).1, (div_le_iff₀ H.2).mpr (range h H.1).2⟩
    · exact ⟨hd.2, by linarith [hd.2]⟩
  have step (h : List Bool) (hh : h.length < n) : C h * p h = C (h ++ [true]) := by
    by_cases H : 0 < C h
    · simp only [p, ite_eq_left (And.intro hh H)]; field_simp
    · have hz := le_antisymm (le_of_not_gt H) (hn h hh.le)
      have := (range h hh).1; have := (range h hh).2
      simp_all; linarith
  have path (h u : List Bool) (hu : h.length + u.length ≤ n) :
      C h * mass p h u = C (h ++ u) := by
    induction u generalizing h with
    | nil => simp [mass]
    | cons b u ih =>
      have hh : h.length < n := by simp at hu; omega
      have hb : C h * (if b then p h else 1 - p h) = C (h ++ [b]) := by
        cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false]
        · linarith [step h hh, split h hh, mul_sub (C h) 1 (p h)]
        · exact step h hh
      rw [mass, ← mul_assoc, hb, ih (h ++ [b]) (by simp at hu ⊢; omega)]; simp
  exact ⟨p, hp, fun u hu ↦ by simpa [hroot] using path [] u (by simpa)⟩

private noncomputable abbrev row {l d m : ℕ} (E : Bits l → Fin d → Fin m) (T : Finset (Fin m))
    (w : Bits l) := (univ.filter fun i ↦ E w i ∈ T).card / (d : ℝ)

/-- **Supplied finite seeded extractor.**
A table on $\ell$ bits with $d$ seeds and $m$ outputs must send each nonnegative law of total
mass one with atom cap $c$, together with a uniform seed, to a law giving every output event $T$
mass at most $|T|/m+e$. The definition imposes no size condition: it holds trivially for $e\ge0$
when $d=0$, and it is used below only with $d>0$. For $d>0$, one-sided upper bounds suffice since
every complementary event is also tested.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Definition 6.13, p. 176; here all output events are tested in finite uniform probability units. The table is an assumption, not the explicit construction in Theorem 6.29. -/
abbrev Extracts {l d m : ℕ} (E : (Fin l → Bool) → Fin d → Fin m) (c e : ℝ) :=
  ∀ a : (Fin l → Bool) → ℝ, (∀ w, 0 ≤ a w ∧ a w ≤ c) → ∑ w, a w = 1 →
    ∀ T : Finset (Fin m), (∑ w, a w * ((univ.filter fun i ↦ E w i ∈ T).card / (d : ℝ))) ≤
      (T.card : ℝ) / m + e

/-- **Deterministic majority with ties resolved to false.**
Given the Boolean outputs at all $d$ positions, return true exactly when strictly more than
half are true. No seed or tie-breaking randomness is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.15, p. 177; the source takes a majority across seeds and this finite vote fixes its tie convention. -/
@[expose] def vote {d : ℕ} (f : Fin d → Bool) := decide (d < 2 * (univ.filter (fun i ↦ f i)).card)

private lemma wrong {d : ℕ} (f : Fin d → Bool) (b : Bool) (hb : vote f ≠ b) :
    d ≤ 2 * (univ.filter (fun i ↦ f i ≠ b)).card := by
  cases b with
  | false => simpa [vote, Bool.not_eq_false] using (le_of_lt (show d < 2 * #{i | f i} by
      simpa [vote] using hb))
  | true =>
    have H : ¬ d < 2 * #{i | f i} := by simpa [vote] using hb
    have e := card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i ↦ f i = true)
    simp only [card_univ, Fintype.card_fin] at e
    change d ≤ 2 * #{i | ¬ f i = true}; omega

/-- **Error bound uniform over the preceding bits.**
On the next $\ell$ bits of an unpredictable source, evaluate a fixed decision algorithm
on each of the $d>0$ table outputs and vote. If its uniform-coin error is at most $g$ and
the table extracts at cap $(1-\delta)^\ell$ with error $e$, the vote errs with conditional
probability at most $2(g+e)$ after any prefix, even a prefix selected by earlier votes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.1.3, Proposition 6.15, p. 177 and §6.3.1, Theorem 6.29, p. 191; here the finite seed-vote estimate is applied conditionally to every consecutive block using its derived cap. -/
theorem block_error {l d m : ℕ} [NeZero d] {p : List Bool → ℝ} {δ e g : ℝ}
    (hp : Unpredictable p δ) (E : (Fin l → Bool) → Fin d → Fin m) (he : Extracts E ((1 - δ) ^ l) e)
    (A : Fin m → Bool) (b : Bool) (ha : ((univ.filter fun y ↦ A y ≠ b).card : ℝ) / m ≤ g)
    (h : List Bool) : (∑ w, if vote (fun i ↦ A (E w i)) ≠ b then mass p h (List.ofFn w) else 0) ≤
      2 * (g + e) := by
  let T := univ.filter fun y ↦ A y ≠ b
  let a (w : Bits l) := mass p h (List.ofFn w)
  have hn w : 0 ≤ a w := (bounds hp h _).1.le
  have hh := he a (fun w ↦ ⟨hn w, ((conditional_block hp h l).2 w).2⟩) (total ..) T
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.trans (add_le_add_left ha _))
    (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_sum]; apply sum_le_sum; intro w _
  change (if vote _ ≠ b then a w else 0) ≤ 2 * (a w * row E T w)
  have hr : 0 ≤ row E T w := by unfold row; positivity
  split_ifs with hw
  · have H := wrong (fun i ↦ A (E w i)) b hw
    have h : 1 ≤ 2 * row E T w := by
      simp only [row, T, mem_filter, mem_univ, true_and]
      rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos d)), one_mul]; exact_mod_cast H
    nlinarith [mul_le_mul_of_nonneg_left h (hn w)]
  · exact mul_nonneg (by norm_num) (mul_nonneg (hn w) hr)

/-- **Mass of a sequence of consecutive blocks.**
An array of $t$ blocks of $\ell$ bits is read in chronological order. Its probability from
history $h$ is the path probability of this one bit string, not a product of marginal laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Definition 6.26, p. 189; the book conditions each block on earlier ones. Here the joint law is defined by concatenating actual bit arrays. -/
@[expose] noncomputable def transcript {l t : ℕ} (p : List Bool → ℝ) (h : List Bool)
    (W : Fin t → Fin l → Bool) := mass p h ((List.ofFn fun j ↦ List.ofFn (W j)).flatten)

private lemma extend {l t : ℕ} (p : Kernel) (h : List Bool) (w : Bits l) (v : Fin t → Bits l) :
    transcript p h (Fin.cons w v) = mass p h (List.ofFn w) * transcript p (h ++ List.ofFn w) v := by
  unfold transcript
  rw [List.ofFn_succ (f := fun i ↦ List.ofFn ((Fin.cons (α := fun _ ↦ Bits l) w v) i))]
  simp only [Fin.cons_zero, Fin.cons_succ, List.flatten_cons, join]

/-- **Normalization on complete transcripts.**
For any valid history-dependent bit kernel, nonnegative weights of the arrays of $t$ blocks
sum to one after every history. No assumption on dependence between blocks is needed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Definition 6.26, p. 189; the text starts with a joint distribution. Normalization of the kernel-generated transcript is checked here. -/
theorem transcript_law {p : List Bool → ℝ} {δ : ℝ} (hp : Unpredictable p δ) (h : List Bool)
    (t l : ℕ) : (∀ W : Fin t → Fin l → Bool, 0 ≤ transcript p h W) ∧
      ∑ W : Fin t → Fin l → Bool, transcript p h W = 1 := by
  refine ⟨fun W ↦ (bounds hp h _).1.le, ?_⟩
  induction t generalizing h with
  | zero => simp [transcript, mass]
  | succ t ih => rw [peel]; simpa only [extend, ← mul_sum, ih, mul_one] using total p h l

/-- **View one bit string as consecutive blocks.**
Split a length-$t\ell$ input by the row-major offset $j\ell+i$. The inverse map recovers the
original chronological string; neither direction takes a random seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, pp. 189, 191; here the book's consecutive-block partition is an explicit equivalence of finite array types. -/
@[expose] def blocks (t l : ℕ) : (Fin (t * l) → Bool) ≃ (Fin t → Fin l → Bool) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

/-- **Error on raw bits equals error on the block transcript.**
Any Boolean procedure on $t$ blocks, in particular the two votes below, runs on a single
chronological input via `blocks`. Its exact conditional failure mass does not change.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Theorem 6.29, p. 191; the source simulates using one string. Here equality of error before and after reshaping is proved for every block decision. -/
theorem raw_error (p : List Bool → ℝ) (h : List Bool) (t l : ℕ) (B : (Fin t → Fin l → Bool) → Bool)
    (b : Bool) : (∑ s, if B (blocks t l s) ≠ b then mass p h (List.ofFn s) else 0) =
      ∑ W, if B W ≠ b then transcript p h W else 0 := by
  rw [← Equiv.sum_comp (blocks t l) (fun W ↦ if B W ≠ b then transcript p h W else 0)]
  apply sum_congr rfl; intro s _; split_ifs <;> try rfl
  unfold transcript; congr 1; rw [List.ofFn_mul s]; congr 1; congr 1; funext j
  congr 1; funext i; apply congrArg s; apply Fin.ext; change j.val * l + i.val = i.val + l * j.val
  ring

private abbrev misses {l t : ℕ} (S : Bits l → Bool) (b : Bool) (W : Fin t → Bits l) :=
  ∑ j, if S (W j) ≠ b then (1 : ℕ) else 0

private lemma local_moment {p : Kernel} {l : ℕ} (S : Bits l → Bool) (b : Bool) (h : List Bool)
    {β z : ℝ} (hz : 1 ≤ z)
    (he : (∑ w, if S w ≠ b then mass p h (List.ofFn w) else 0) ≤ β) :
    ∑ w, mass p h (List.ofFn w) * z ^ (if S w ≠ b then 1 else 0 : ℕ) ≤ 1 + (z - 1) * β := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hz)) 1)
  conv_rhs => lhs; rw [← total p h l]
  rw [mul_sum, ← sum_add_distrib]; apply sum_le_sum; intro w _
  split_ifs <;> apply le_of_eq <;> ring

private lemma moment {p : Kernel} {δ β z : ℝ} (hp : Unpredictable p δ) {l : ℕ}
    (S : Bits l → Bool) (b : Bool) (hz : 1 ≤ z) (hb : 0 ≤ β)
    (he : ∀ h, (∑ w, if S w ≠ b then mass p h (List.ofFn w) else 0) ≤ β)
    (h : List Bool) (t : ℕ) : ∑ W : Fin t → Bits l, transcript p h W * z ^ misses S b W ≤
      (1 + (z - 1) * β) ^ t := by
  let C := 1 + (z - 1) * β
  have hc : 0 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (sub_nonneg.mpr hz) hb]
  induction t generalizing h with
  | zero => simp [transcript, mass, misses]
  | succ t ih =>
    rw [peel, pow_succ']; change _ ≤ C * C ^ t
    apply le_trans _ (mul_le_mul_of_nonneg_right (local_moment S b h hz (he h)) (pow_nonneg hc t))
    rw [sum_mul]; apply sum_le_sum; intro w _
    have hw : 0 ≤ mass p h (List.ofFn w) * z ^ (if S w ≠ b then 1 else 0 : ℕ) :=
      mul_nonneg (bounds hp h _).1.le (pow_nonneg (zero_le_one.trans hz) _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih (h ++ List.ofFn w)) hw)
    rw [mul_sum]; apply sum_le_sum; intro v _
    simp only [extend, misses, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_add]
    apply le_of_eq; ring

/-- **Adaptive block-error tail.**
Suppose a deterministic decision $S$ on a single block has error at most $\beta\ge0$ after
every history. For $z\ge1$, the probability of at least $k$ wrong decisions among the next
$t$ blocks is at most $(1+(z-1)\beta)^t/z^k$, even for dependent blocks. This is an
exponential-moment argument using conditional bounds, not an iid Bernoulli model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Theorem 6.29, p. 191; its BPP simulation uses composed extractors. The conditional moment bound for repeated decisions is a separate estimate proved here. -/
theorem error_tail {p : List Bool → ℝ} {δ β z : ℝ} (hp : Unpredictable p δ) {l : ℕ}
    (S : (Fin l → Bool) → Bool) (b : Bool) (hz : 1 ≤ z) (hb : 0 ≤ β)
    (he : ∀ h, (∑ w, if S w ≠ b then mass p h (List.ofFn w) else 0) ≤ β)
    (h : List Bool) (t k : ℕ) : (∑ W : Fin t → Fin l → Bool,
      if k ≤ (univ.filter fun j ↦ S (W j) ≠ b).card then transcript p h W else 0) ≤
      (1 + (z - 1) * β) ^ t / z ^ k := by
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hz) k), sum_mul]
  apply le_trans _ (moment hp S b hz hb he h t); apply sum_le_sum; intro W _
  have hn := (transcript_law hp h t l).1 W
  split_ifs with H
  · apply mul_le_mul_of_nonneg_left _ hn; apply pow_le_pow_right₀ hz
    simpa only [misses, sum_boole, Nat.cast_id] using H
  · simp only [zero_mul]; exact mul_nonneg hn (pow_nonneg (zero_le_one.trans hz) _)

/-- **Decision by two deterministic votes on one weak source.**
Take $2r$ consecutive blocks. On each, vote over all $d$ seeds of the supplied extractor;
then vote over these $2r$ decisions. If $0<\beta=2(g+e)<1/2$, error is at most
$(4\beta(1-\beta))^r$, with base strictly below one. The votes use no external coins
and index $2rd$ seed entries; no computational complexity bound is asserted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.3.1, Theorem 6.29, p. 191;
the source constructs a polynomial-time simulation for fixed positive unpredictability. This
finite alternative assumes an extractor and amplifies consecutive conditional block votes. -/
theorem amplified {l d m : ℕ} [NeZero d] {p : List Bool → ℝ} {δ e g : ℝ}
    (hp : Unpredictable p δ) (E : (Fin l → Bool) → Fin d → Fin m) (he : Extracts E ((1 - δ) ^ l) e)
    (A : Fin m → Bool) (b : Bool) (ha : ((univ.filter fun y ↦ A y ≠ b).card : ℝ) / m ≤ g)
    (h : List Bool) (r : ℕ) (β : ℝ) (hβ : β = 2 * (g + e)) (hb : β ∈ Set.Ioo 0 (1 / 2 : ℝ)) :
    let S w := vote (fun i ↦ A (E w i))
    (∑ W : Fin (2 * r) → Fin l → Bool, if vote (fun j ↦ S (W j)) ≠ b then transcript p h W else 0) ≤
      (4 * β * (1 - β)) ^ r ∧ 4 * β * (1 - β) < 1 := by
  intro S
  let z := (1 - β) / β
  have hz : 1 ≤ z := (le_div_iff₀ hb.1).mpr (by linarith [hb.2])
  have H := error_tail hp S b hz hb.1.le (hβ ▸ block_error hp E he A b ha) h (2 * r) r
  refine ⟨le_trans ?_ (H.trans_eq ?_), by nlinarith [sq_pos_of_pos (sub_pos.mpr hb.2)]⟩
  · apply sum_le_sum; intro W _; split_ifs with h1 h2 h3
    · rfl
    · have := wrong (fun j ↦ S (W j)) b h1; omega
    · exact (transcript_law hp h _ _).1 W
    · rfl
  · rw [pow_mul, ← div_pow]; congr 1; dsimp [z]
    field_simp [hb.1.ne', (show 0 < 1 - β by linarith [hb.2]).ne']; ring

end InformationTheory.UnpredictableBlock
