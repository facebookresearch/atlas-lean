/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Collision extraction by a balanced rectangular seed table

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Lemma 4.8, p. 85; §6.4, Problem 6.4, pp. 204–205. Vadhan relates collision to Euclidean
distance and asks for a Rényi-to-ordinary extraction implication and seed-length results.
Definition 2.50 and the paragraph after it, §2.4.2, p. 37 (restated in §4.1, p. 84), give the
converse for regular digraphs by testing near uniform. No general seed-length construction or
lower bound is given.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.CollisionExtractionOperator

open Finset Real
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

variable {X Y S : Type*}

/-- **Uniform reference mass.** On a nonempty finite alphabet each point has mass $1/N$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8(1), p. 85, uses the uniform reference on $N$ points. -/
noncomputable def unif (A : Type*) [Fintype A] (_ : A) : ℝ := (Fintype.card A : ℝ)⁻¹

/-- **Squared energy of an atom vector.**
Atoms range over a finite set. On probability laws this is collision probability; on arbitrary
signed functions it is the unweighted squared Euclidean norm.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8(1), p. 85, identifies collision probability with squared norm. The same sum is used on
signed test directions here. -/
noncomputable def energy [Fintype X] (v : X → ℝ) := ∑ x, v x ^ 2

/-- **Seed-table action on signed inputs.** For each input, count every label leading to an
output, including repeated endpoints. With normalized nonnegative input and a nonempty seed
alphabet this is the law of the table output for an independent uniform seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4, p. 204, defines extraction with independent uniform seed bits. Here the seed
alphabet is finite and the action is extended linearly to signed vectors. -/
noncomputable def push [Fintype X] [Fintype S] [DecidableEq Y] (table : X → S → Y)
    (v : X → ℝ) (y : Y) : ℝ := ∑ x, v x * ((∑ s, if table x s = y then 1 else 0) / Fintype.card S)

private lemma sum_unif (A : Type*) [Fintype A] [Nonempty A] : ∑ x, unif A x = 1 := by
  simp [unif, Fintype.card_ne_zero]

/-- **Collision excess is centered energy.**
The alphabet is finite and nonempty. For a vector of total mass one the
collision sum minus its uniform baseline is exactly the squared norm after subtracting the
uniform vector. No pointwise sign restriction is needed for this algebraic identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8(1), p. 85, states the identity for probability vectors. Here only the normalization is
required. -/
theorem excess [Fintype X] [Nonempty X] (p : X → ℝ) (hp : ∑ x, p x = 1) :
    energy p - (Fintype.card X : ℝ)⁻¹ = energy (fun x ↦ p x - unif X x) := by
  have hx : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [energy, unif, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hp,
    sum_const, card_univ, nsmul_eq_mul]; field_simp; ring

variable [Fintype X] [Fintype S] [Fintype Y] [DecidableEq Y]

private lemma total (table : X → S → Y) [Nonempty S] (v : X → ℝ) :
    (∑ y, push table v y) = ∑ x, v x := by
  unfold push; rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [← mul_sum, ← sum_div, sum_comm]; simp [Fintype.card_ne_zero]

private lemma shift (table : X → S → Y) (hbal : push table (unif X) = unif Y)
    (f : X → ℝ) (t : ℝ) (y : Y) :
    push table (fun x ↦ unif X x + t * f x) y - unif Y y = t * push table f y := by
  rw [← congrFun hbal y]; simp only [push, add_mul, sum_add_distrib, add_sub_cancel_left]
  simp only [mul_assoc, ← mul_sum]

private lemma center (table : X → S → Y) (hbal : push table (unif X) = unif Y) (p : X → ℝ) :
    (fun y ↦ push table p y - unif Y y) = push table (fun x ↦ p x - unif X x) := by
  funext y; simpa using shift table hbal (fun x ↦ p x - unif X x) 1 y

private lemma scale (v : X → ℝ) (t : ℝ) : energy (fun x ↦ t * v x) = t^2 * energy v := by
  simp only [energy, mul_pow, mul_sum]

private lemma from_signed [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) {gain : ℝ}
    (h : ∀ f : X → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ gain * energy f)
    (p : X → ℝ) (hp : ∑ x, p x = 1) :
    energy (push table p) - (Fintype.card Y : ℝ)⁻¹ ≤
          gain * (energy p - (Fintype.card X : ℝ)⁻¹) := by
  rw [excess p hp, excess _ ((total table p).trans hp), center table hbal p]
  exact h _ (by rw [sum_sub_distrib, hp, sum_unif, sub_self])

/-- **Local probability tests characterize the centered operator bound.** Assume a finite table
sends uniform input to uniform output. For any prescribed positive coordinate radius, a squared
norm bound on every signed zero-sum input is equivalent to its collision-excess ratio bound on
all strictly positive probability laws inside that radius of uniform. The inequality is written
without division and therefore includes uniform inputs and zero operators.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8 and the proof of Theorem 4.6, pp. 85–86, express spectral contraction for a square walk
via collision excess. Definition 2.50 and the paragraph after it, §2.4.2, p. 37 (restated in
§4.1, p. 84), show for a regular digraph that the ratio over probability distributions equals the
ratio over vectors orthogonal to uniform, by taking $\pi=u+\alpha x$ for small $\alpha$. This
theorem applies that argument to a seed table that maps uniform to uniform; it is not the
converse of Problem 6.4(1). -/
theorem local_iff [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) (gain radius : ℝ) (hr : 0 < radius) :
    (∀ f : X → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ gain * energy f) ↔
      ∀ p : X → ℝ, (∀ x, 0 < p x) → ∑ x, p x = 1 → (∀ x, |p x - unif X x| < radius) →
        energy (push table p) - (Fintype.card Y : ℝ)⁻¹ ≤
          gain * (energy p - (Fintype.card X : ℝ)⁻¹) := by
  constructor
  · intro h p _ hp _; exact from_signed table hbal h p hp
  · intro h f hf
    let B := ∑ x, |f x|
    have hB : 0 ≤ B := sum_nonneg fun _ _ ↦ abs_nonneg _
    let u := (Fintype.card X : ℝ)⁻¹
    have hu : 0 < u := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    let t := min u radius / (1 + B)
    have hpos : 0 < 1 + B := by linarith
    have ht : 0 < t := div_pos (lt_min hu hr) hpos
    have hbound x : |t * f x| < min u radius := by
      rw [abs_mul, abs_of_pos ht]
      have hsmall : |f x| ≤ B := single_le_sum (fun z _ ↦ abs_nonneg (f z)) (mem_univ x)
      calc
        _ ≤ t * B := mul_le_mul_of_nonneg_left hsmall ht.le
        _ < t * (1 + B) := by linarith
        _ = _ := div_mul_cancel₀ _ hpos.ne'
    let p x := unif X x + t * f x
    have hnorm : ∑ x, p x = 1 := by simp [p, sum_add_distrib, ← mul_sum, hf, sum_unif]
    have test := h p (fun x ↦ by
      have hx := (abs_lt.mp (hbound x)).1
      change 0 < u + t * f x; linarith [min_le_left u radius]) hnorm (fun x ↦ by
        simpa [p] using (hbound x).trans_le (min_le_right u radius))
    rw [excess _ ((total table p).trans hnorm), excess _ hnorm] at test
    simp only [p, shift table hbal, add_sub_cancel_left, scale] at test
    exact le_of_mul_le_mul_left (by simpa only [mul_left_comm gain] using test) (sq_pos_of_pos ht)

/-- **Testing all probability vectors.**
Inputs, seeds and outputs range over finite nonempty sets. On a table preserving uniformity, the
excess collision inequality for every probability input is equivalent to the squared operator
inequality for all signed zero-sum vectors. No lower bound on input entropy is imposed here.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
proof of Theorem 4.6, pp. 85–86, uses the collision ratio of a square walk. Here the reverse
implication follows for rectangular tables by testing near uniform. -/
theorem probability_iff [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) (gain : ℝ) :
    (∀ f : X → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ gain * energy f) ↔
      ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
        energy (push table p) - (Fintype.card Y : ℝ)⁻¹ ≤
          gain * (energy p - (Fintype.card X : ℝ)⁻¹) :=
  ⟨fun h p _ hp ↦ from_signed table hbal h p hp, fun h ↦
    (local_iff table hbal gain 1 zero_lt_one).mpr fun p hpos hp _ ↦ h p (fun x ↦ (hpos x).le) hp⟩

/-- **Collision entropy in bits.** For a real function $p$ on a finite type, take the negative
base-two logarithm of its collision sum $\sum_x p(x)^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4, p. 204, measures both source and output in Rényi entropy; here the finite atom
formula uses the base-two logarithm explicitly. -/
noncomputable def bits (p : X → ℝ) : ℝ := -logb 2 (energy p)

private lemma energy_pos [Nonempty X] (p : X → ℝ) (hp : ∑ x, p x = 1) : 0 < energy p := by
  have h := excess p hp
  have hn : 0 ≤ energy (fun x ↦ p x - unif X x) := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hc : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  linarith [inv_pos.mpr hc]

private lemma bits_iff [Nonempty X] (p : X → ℝ) (hp : ∑ x, p x = 1) (k : ℝ) :
    k ≤ bits p ↔ energy p ≤ (2 : ℝ) ^ (-k) := by
  rw [bits, le_neg, Real.logb_le_iff_le_rpow (by norm_num) (energy_pos p hp)]

private lemma tv_sq [Nonempty X] (p : X → ℝ) (hp : ∑ x, p x = 1) :
    (2 * tvDist p (unif X))^2 ≤ Fintype.card X * energy p - 1 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset X) (fun _ ↦ (1 : ℝ))
    (fun x ↦ |p x - unif X x|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  change _ ≤ _ * energy (fun x ↦ p x - unif X x) at h
  rw [← excess p hp, mul_sub, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
  rw [tvDist_eq_sum_abs_sub_div_two]; convert h using 1; ring

omit [DecidableEq Y] in
/-- **Convert an output entropy deficit to total variation.** For a real function $p$ of total
mass one on $M>0$ points, a deficit of at most $e$ bits is exactly $M\,\mathrm{CP}\le2^e$.
It implies TV at most $\sqrt{2^e-1}/2$; for $0\le e\le1$ this is at most $\sqrt e/2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(1), p. 204, asks for ordinary extraction with error $O(\sqrt e)$. The exact base-two
collision threshold and explicit TV constants are shown here. -/
theorem deficit_bound [Nonempty Y] (p : Y → ℝ) (hp : ∑ y, p y = 1) (e : ℝ) :
    (logb 2 (Fintype.card Y) - e ≤ bits p ↔ Fintype.card Y * energy p ≤ (2 : ℝ) ^ e) ∧
    (logb 2 (Fintype.card Y) - e ≤ bits p → tvDist p (unif Y) ≤ √(2 ^ e - 1) / 2) ∧
    (0 ≤ e → e ≤ 1 → √((2 : ℝ) ^ e - 1) / 2 ≤ √e / 2) := by
  have hc : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have he : (logb 2 (Fintype.card Y) - e ≤ bits p) ↔ Fintype.card Y * energy p ≤ (2 : ℝ)^e := by
    rw [bits_iff p hp, neg_sub, Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num) (by norm_num) hc, le_div_iff₀ hc, mul_comm (energy p)]
  refine ⟨he, fun hh ↦ ?_, fun h0 h1 ↦ ?_⟩
  · have hl := (tv_sq p hp).trans (sub_le_sub_right (he.mp hh) 1)
    have hn : 0 ≤ (2 : ℝ) ^ e - 1 := (sq_nonneg _).trans hl
    nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg ((2 : ℝ) ^ e - 1)]
  · have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
      (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) (sub_nonneg.mpr h1) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.rpow_zero, Real.rpow_one] at h
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by norm_num)

/-- **Sufficient spectral criterion for a seeded Rényi extractor.**
Inputs, seeds and outputs range over finite nonempty sets. Assume uniformity is preserved and the
centered squared operator gain is at most $g\ge0$. If $1/M+g(2^{-k}-1/N)\le2^e/M$, every input
with collision entropy at least $k$ produces an output with collision entropy at least $\log_2
M-e$, hence with the stated TV error. The seed is hidden. This does not assert that all
fixed-threshold extractors satisfy the operator bound.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4, pp. 204–205, asks for extraction and seed bounds; Theorem 6.22, pp. 183–184,
concerns a square expander construction. Here a finite rectangular table and its centered bound
are supplied; no asymptotic seed bound is proved. -/
theorem spectral_extraction [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) {gain k e : ℝ} (hg : 0 ≤ gain)
    (hs : ∀ f : X → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ gain * energy f)
    (hc : (Fintype.card Y : ℝ)⁻¹ + gain * (2 ^ (-k) - (Fintype.card X : ℝ)⁻¹) ≤
      2 ^ e / Fintype.card Y) (p : X → ℝ) (hp : ∑ x, p x = 1) (hk : k ≤ bits p) :
    logb 2 (Fintype.card Y) - e ≤ bits (push table p) ∧
      tvDist (push table p) (unif Y) ≤ √(2 ^ e - 1) / 2 := by
  have ho := (total table p).trans hp
  have hb := deficit_bound (push table p) ho e
  have hin := (bits_iff p hp k).mp hk
  have hout := from_signed table hbal hs p hp
  have hY : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have he : logb 2 (Fintype.card Y) - e ≤ bits (push table p) := by
    apply hb.1.mpr; rw [mul_comm, ← le_div_iff₀ hY]; nlinarith [mul_le_mul_of_nonneg_left hin hg]
  exact ⟨he, hb.2.1 he⟩

/-- **An entropy-threshold extractor also extracts in TV.**
Inputs, seeds and outputs range over finite nonempty sets. Assume only the fixed-threshold Rényi
guarantee for this table: every input law with at least $k$ collision-entropy bits has output
deficit at most $e$. Then every ordinary $k$-source (atoms at most $2^{-k}$) has TV error at most
$\sqrt{2^e-1}/2$. Balance and a spectral estimate are not hypotheses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Problem 6.4(1), p. 204, asks for error $O(\sqrt e)$ for ordinary extraction. The explicit bound
here uses the collision entropy implied by the input atom cap. -/
theorem ordinary [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y) (k e : ℝ)
    (hyp : ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 → k ≤ bits p →
      logb 2 (Fintype.card Y) - e ≤ bits (push table p)) (p : X → ℝ) (hn : ∀ x, 0 ≤ p x)
    (hp : ∑ x, p x = 1) (hc : ∀ x, p x ≤ (2 : ℝ)^(-k)) :
    tvDist (push table p) (unif Y) ≤ √(2 ^ e - 1) / 2 := by
  apply (deficit_bound _ ((total table p).trans hp) e).2.1
  apply hyp p hn hp; apply (bits_iff p hp k).mpr
  calc
    _ ≤ ∑ x, p x * (2 : ℝ)^(-k) := sum_le_sum fun x _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hc x) (hn x)
    _ = _ := by rw [← sum_mul, hp, one_mul]

/-- **The output law and its exact centered excess.**
Inputs, seeds and outputs range over finite nonempty sets. A nonnegative normalized input and a
uniform independent seed induce a normalized nonnegative output. For a balanced table, its
collision probability above $1/M$ equals the squared energy of the transported signed input
deviation. In particular the input and output cardinalities need not agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Lemma 4.8(1), p. 85, centers a single probability vector. The identity with the centered input
pushed through a rectangular seed table is derived here. -/
theorem output [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) (p : X → ℝ) (hn : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    (∀ y, 0 ≤ push table p y) ∧ (∑ y, push table p y) = 1 ∧
      energy (push table p) - (Fintype.card Y : ℝ)⁻¹ =
        energy (push table (fun x ↦ p x - unif X x)) := by
  have ho := (total table p).trans hp
  refine ⟨fun y ↦ sum_nonneg fun x _ ↦ mul_nonneg (hn x) (div_nonneg ?_ (Nat.cast_nonneg _)),
    ho, (excess _ ho).trans (congrArg energy (center table hbal p))⟩
  exact sum_nonneg fun s _ ↦ by split_ifs <;> norm_num

/-- **Direct spectral error bound.**
Inputs, seeds and outputs range over finite nonempty sets. A squared centered gain $g$ bounds the
output TV by half the square root of $Mg(\mathrm{CP}(p)-1/N)$. This uses the input's actual
collision probability rather than replacing it by a min-entropy cap. For centered Euclidean norm
gain $\lambda$, take $g=\lambda^2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Theorem 6.22 and discussion, pp. 183–184, use square expander walks for explicit
extraction. This estimate uses a supplied rectangular table. -/
theorem spectral_tv [Nonempty X] [Nonempty S] [Nonempty Y] (table : X → S → Y)
    (hbal : push table (unif X) = unif Y) {gain : ℝ}
    (hs : ∀ f : X → ℝ, ∑ x, f x = 0 → energy (push table f) ≤ gain * energy f)
    (p : X → ℝ) (hp : ∑ x, p x = 1) : tvDist (push table p) (unif Y) ≤
      √(Fintype.card Y * (gain * (energy p - (Fintype.card X : ℝ)⁻¹))) / 2 := by
  have h := mul_le_mul_of_nonneg_left (from_signed table hbal hs p hp)
    (Nat.cast_nonneg (Fintype.card Y))
  rw [mul_sub, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h
  have hsq := (tv_sq _ ((total table p).trans hp)).trans h
  have hn := (sq_nonneg _).trans hsq
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (Fintype.card Y *
    (gain * (energy p - (Fintype.card X : ℝ)⁻¹)))]

end MathlibExt.InformationTheory.CollisionExtractionOperator
