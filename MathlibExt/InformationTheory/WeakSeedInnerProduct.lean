/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import MathlibExt.Probability.FiniteStatisticalDistance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# One-bit inner-product extraction from two independent finite sources

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2, Theorem 6.18, pp. 179–180. The leftover hash lemma in the source uses an independent uniform
seed. Here the inner product is a specific one-bit map on two independent sources, and the effect
of a nonuniform second source is established separately.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.InformationTheory.WeakSeedInnerProduct

open Finset Real MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing (tvDist tvDist_eq_sum_abs_sub_div_two)

variable {n : ℕ}

/-- **Binary vector.** Inputs and seeds range over the same finite binary vector space,
including its single empty vector at length zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, p. 179, considers hashing bit strings. The two equal binary vector alphabets here
specify a particular one-bit family. -/
abbrev Word (n : ℕ) := Fin n → ZMod 2

/-- **Dot-product hash.** Sum products of corresponding coordinates modulo two. The sign used
below is positive at zero and negative at one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18, pp. 179–180, concerns uniform universal hashing. This particular bilinear
hash is analyzed also for independent nonuniform seeds. -/
def dot (x y : Word n) : ZMod 2 := ∑ i, x i * y i

/-- **Character sign.** Encode the parity of the dot product as a real value in $\{-1,1\}$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, pp. 178–180, compares hash output with uniform. This sign representation computes the
one-bit discrepancy in the present analysis. -/
def phase (x y : Word n) : ℝ := if dot x y = 0 then 1 else -1

/-- **Signed conditional bias.** For a fixed seed, take the expectation of the character sign
under the first source's atom masses. The sign is not discarded before averaging for a hidden seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, pp. 179–180, bounds a joint distance for uniform hashing. These conditional
coefficients are for the dot-product family, independently of the seed law. -/
noncomputable def bias (p : Word n → ℝ) (y : Word n) : ℝ := ∑ x, p x * phase x y

/-- **Conditional bit law.** Sum the first source's mass over the actual parity fiber at this
seed. A true output denotes a nonzero dot product. With independent seeds this conditional law
and the seed marginal determine both the public and the hidden experiments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16, pp. 178–179, retains the seed. This explicit fiber formula specializes the
experiment to one parity bit. -/
noncomputable def bitLaw (p : Word n → ℝ) (y : Word n) (b : Bool) : ℝ :=
  ∑ x, if decide (dot x y ≠ 0) = b then p x else 0

private lemma sign_sum (a b : ZMod 2) : (if a+b=0 then 1 else -1 : ℝ) =
    (if a=0 then 1 else -1) * (if b=0 then 1 else -1) := by
  have h (z : ZMod 2) : z = 0 ∨ z = 1 := by decide +revert
  rcases h a with rfl|rfl <;> rcases h b with rfl|rfl <;> norm_num; decide

private lemma translate (x v y : Word n) : phase (x+v) y = phase x y * phase v y := by
  simp only [phase, dot, Pi.add_apply, add_mul, sum_add_distrib]; exact sign_sum ..

private lemma symm (x y : Word n) : phase x y = phase y x := by
  have he : dot x y = dot y x := sum_congr rfl fun i _ ↦ mul_comm ..
  simp only [phase, he]

private lemma cancels {I : Type*} [AddGroup I] [Fintype I] (f : I → ℝ) (v : I)
    (h : ∀ i, f (i + v) = -f i) : ∑ i, f i = 0 := by
  have H := Equiv.sum_comp (Equiv.addRight v) f
  change (∑ i, f (i + v)) = ∑ i, f i at H; simp_rw [h] at H; rw [sum_neg_distrib] at H; linarith

private lemma orth (x z : Word n) :
    (∑ y, phase x y * phase z y) = if x = z then (2 : ℝ)^n else 0 := by
  split_ifs with he
  · subst z; have h y : phase x y * phase x y = 1 := by unfold phase; split_ifs <;> norm_num
    simp [h, Word]
  · obtain ⟨i,hi⟩ := (show ∃ i, x i ≠ z i by simpa [funext_iff] using he)
    let v : Word n := Pi.single i (1 : ZMod 2)
    have hd (a : Word n) : dot v a = a i := by simp [dot, v, Pi.single_apply, ite_mul]
    have hn : phase v x * phase v z = -1 := by
      have bit (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
      rcases bit (x i) with h|h <;> rcases bit (z i) with h'|h' <;> simp_all [phase]
    apply cancels _ v; intro y
    rw [symm x (y+v), symm z (y+v), translate, translate, symm y x, symm y z]
    linear_combination (phase x y * phase z y) * hn

private lemma parseval (p : Word n → ℝ) : (∑ y, bias p y ^ 2) = 2^n * ∑ x, p x ^ 2 := by
  have H (y : Word n) : (bias p y)^2 = ∑ x, ∑ z, p x * p z * (phase x y * phase z y) := by
    simp only [bias, sq, sum_mul, mul_sum]; apply sum_congr rfl; intro x _
    exact sum_congr rfl fun z _ ↦ by ring
  simp_rw [H]; rw [sum_comm]; apply Eq.trans _ (mul_sum ..).symm; apply sum_congr rfl; intro x _
  rw [sum_comm]; simp_rw [← mul_sum, orth]; simp [mul_ite, sum_ite_eq, sq]; ring

private lemma bit_stats (p : Word n → ℝ) (y : Word n) (hp : ∑ x, p x = 1) :
    bitLaw p y false + bitLaw p y true = 1 ∧ bitLaw p y false - bitLaw p y true = bias p y := by
  constructor
  · rw [bitLaw, bitLaw, ← sum_add_distrib, ← hp]; apply sum_congr rfl; intro x _
    by_cases hx : dot x y = 0 <;> simp [hx]
  · rw [bitLaw, bitLaw, ← sum_sub_distrib, bias]; apply sum_congr rfl; intro x _
    by_cases hx : dot x y = 0 <;> simp [phase,hx]

private lemma bit_tv (f : Bool → ℝ) (hf : f false + f true = 1) :
    tvDist f (fun _ ↦ 1/2) = |f false - f true| / 2 := by
  rw [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool]
  have h : f false - 1/2 = (f false - f true)/2 := by linarith
  have h' : f true - 1/2 = -((f false - f true)/2) := by linarith
  rw [h,h', abs_neg, abs_div]; norm_num

/-- **Exact public and hidden one-bit distances.** For two independent finite binary sources,
revealing the second word gives half its weighted average of absolute conditional biases. With
that word hidden the distance is half the absolute signed average, never larger. The reference
retains the real seed marginal in the public experiment rather than replacing it by uniform.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Definition 6.16 and Theorem 6.18, pp. 178–180, use an independent uniform seed. These exact
profiles allow a second independent source with arbitrary atom weights. -/
theorem profiles (p q : Word n → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) (hn : ∀ y, 0 ≤ q y) :
    let pub := tvDist (sharedMass q (bitLaw p)) (sharedMass q (fun _ _ ↦ 1/2))
    let hid := tvDist (mixtureMass q (bitLaw p)) (fun _ ↦ 1/2)
    pub = (∑ y, q y * |bias p y|)/2 ∧ hid = |∑ y, q y * bias p y|/2 ∧ hid ≤ pub := by
  intro pub hid
  have he := bit_stats p
  have hb : pub = (∑ y, q y * |bias p y|)/2 := by
    dsimp [pub]; rw [tvDist_sharedMass hn, sum_div]; apply sum_congr rfl; intro y _
    rw [bit_tv _ (he y hp).1, (he y hp).2]; ring
  have hc : hid = |∑ y, q y * bias p y|/2 := by
    dsimp only [hid]; rw [bit_tv]
    · congr 2; simp only [mixtureMass, ← sum_sub_distrib, ← mul_sub, (he _ hp).2]
    · simp only [mixtureMass, ← sum_add_distrib, ← mul_add, (he _ hp).1, mul_one,hq]
  refine ⟨hb,hc,?_⟩; rw [hb,hc]; apply div_le_div_of_nonneg_right _ (by norm_num)
  simpa [abs_mul, abs_of_nonneg (hn _)] using abs_sum_le_sum_abs (fun y ↦ q y * bias p y) univ

private lemma cs {I : Type*} (T : Finset I) (f g : I → ℝ) :
    (∑ i ∈ T, f i * |g i|)^2 ≤ (∑ i ∈ T, f i ^ 2) * ∑ i ∈ T, g i ^ 2 := by
  simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq T f (fun i ↦ |g i|)

/-- **Independent weak sources, with the second source public.** On the finite binary cube,
write $P,Q$ for the two collision probabilities. The public TV error is at most
$\sqrt{2^n P Q}/2$, and hence at most $\sqrt{2^n P c}/2$ when every seed atom is at most $c$.
A separate estimate isolates the exceptional all-zero seed; its output is always zero. The
hidden error is no larger. Interchanging the input laws gives the public-first analogue.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18, pp. 179–180, assumes a uniform independent seed. The two-source collision
and zero-seed refinements for the binary inner product are proved here. -/
theorem collision_bound (p q : Word n → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (hn : ∀ y, 0 ≤ q y) {c : ℝ} (cap : ∀ y, q y ≤ c) :
    let P := ∑ x, p x ^ 2
    let Q := ∑ y, q y ^ 2
    let err := tvDist (sharedMass q (bitLaw p)) (sharedMass q (fun _ _ ↦ 1/2))
    err ≤ √(2^n * P * Q) / 2 ∧ √(2^n * P * Q) / 2 ≤ √(2^n * P * c) / 2 ∧
      err ≤ (q 0 + √((Q - q 0 ^ 2) * (2^n * P - 1))) / 2 := by
  classical
  intro P Q err
  have h : err = _ := (profiles p q hp hq hn).1
  have hP : 0 ≤ P := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hQ : 0 ≤ Q := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN : (0 : ℝ) ≤ 2^n := by positivity
  have H := cs univ q (bias p); rw [parseval] at H
  have hc : Q ≤ c := by
    rw [← one_mul c, ← hq, sum_mul]; exact sum_le_sum fun y _ ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_left (cap y) (hn y)
  refine ⟨?_, div_le_div_of_nonneg_right (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left hc (mul_nonneg hN hP))) (by norm_num), ?_⟩
  · change _ ≤ Q * (2^n * P) at H; rw [h, mul_comm (2^n*P)]
    exact div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le H) (by norm_num)
  · let T := (univ : Finset (Word n)).erase 0
    have hb : bias p 0 = 1 := by simp [bias, phase, dot, hp]
    have h1 := sum_erase_add univ (fun y ↦ q y ^ 2) (mem_univ (0 : Word n))
    have h2 := sum_erase_add univ (fun y ↦ bias p y ^ 2) (mem_univ (0 : Word n))
    have h3 := sum_erase_add univ (fun y ↦ q y * |bias p y|) (mem_univ (0 : Word n))
    simp only [hb, abs_one, mul_one, one_pow, parseval] at h2 h3
    have H' := cs T q (bias p)
    rw [show (∑ y ∈ T, q y ^ 2) = Q-q 0^2 by linarith only [h1],
      show (∑ y ∈ T, bias p y ^ 2) = 2^n*P-1 by linarith only [h2]] at H'
    rw [h, ← h3]; linarith [Real.le_sqrt_of_sq_le H']

open scoped Classical in
/-- **Uniform affine-source law.** Sample uniformly on the translate $a+V$ of a binary
subspace. The normalizer is the subspace cardinality, nonzero even in dimension zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, pp. 179–180, allows arbitrary min-entropy sources with uniform seed. The coset
source is used here for an exact weak-seed specialization. -/
noncomputable def affine (V : Submodule (ZMod 2) (Word n)) (a x : Word n) : ℝ :=
  if x-a ∈ V then (Nat.card V : ℝ)⁻¹ else 0

open scoped Classical in
private lemma affine_avg (V : Submodule (ZMod 2) (Word n)) (a : Word n) (f : Word n → ℝ) :
    (∑ x, affine V a x * f x) = (∑ u : V, f (u.val+a)) / Nat.card V := by
  classical
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x ↦ affine V a x * f x)]
  change (∑ x, affine V a (x+a) * f (x+a)) = _
  simp only [affine, add_sub_cancel_right, ite_mul, zero_mul, ← sum_filter, ← mul_sum,
    div_eq_inv_mul]
  congr 1; exact sum_subtype _ (by simp) _

open scoped Classical in
/-- **The affine conditional bias is supported on the annihilator.** When $X$ is uniform on
$a+V$, a seed orthogonal to all of $V$ gives the sign of $a\cdot y$. For every other seed the
conditional bit is exactly fair, by translation inside $V$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, pp. 179–180, analyzes uniform hashing. This exact profile for a weak seed and a binary
affine source is derived here. -/
theorem affine_bias (V : Submodule (ZMod 2) (Word n)) (a y : Word n) :
    bias (affine V a) y = if ∀ v ∈ V, dot v y = 0 then phase a y else 0 := by
  classical
  unfold bias; rw [affine_avg]; simp_rw [translate]; rw [← sum_mul]
  split_ifs with h
  · have he (v : V) : phase v y = 1 := by simp [phase, h v v.property]
    simp [he, Nat.card_eq_fintype_card, Fintype.card_ne_zero]
  · push Not at h; obtain ⟨v,hv,hbit⟩ := h
    have he (u : V) : phase ((u + (⟨v,hv⟩ : V) : V) : Word n) y = -phase u y := by
      change phase (u.val+v) y = _; rw [translate]; simp [phase, hbit]
    simp [cancels (fun u : V ↦ phase u y) ⟨v,hv⟩ he]

private lemma affine_total (V : Submodule (ZMod 2) (Word n)) (a : Word n) :
    ∑ x, affine V a x = 1 := by
  classical
  simpa [Nat.card_eq_fintype_card, Fintype.card_ne_zero] using affine_avg V a (fun _ ↦ (1 : ℝ))

open scoped Classical in
/-- **Exact public error for two independent affine sources.** For $X$ uniform on $a+V$ and
$Y$ uniform on $b+W$, the TV when revealing $Y$ is one half the size of the intersection of
$b+W$ with the annihilator of $V$, divided by $|W|$. With $Y$ hidden, replace that intersection
size by the absolute difference of its counts with $a\cdot y=0$ and $a\cdot y=1$. Thus the
shift of the first source matters for cancellation, not for its public error.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.1, Theorem 6.18, pp. 179–180, is a uniform-seed theorem. This intersection profile for two
independent affine sources is an additional dot-product calculation. -/
theorem affine_profiles (V W : Submodule (ZMod 2) (Word n)) (a b : Word n) :
    let I := univ.filter (fun y : Word n ↦ y-b ∈ W ∧ ∀ v ∈ V, dot v y = 0)
    let p := affine V a
    let q := affine W b
    tvDist (sharedMass q (bitLaw p)) (sharedMass q (fun _ _ ↦ 1/2)) =
      I.card / (2 * (Nat.card W : ℝ)) ∧
      tvDist (mixtureMass q (bitLaw p)) (fun _ ↦ 1/2) =
        |((I.filter (dot a · = 0)).card : ℝ) - (I.filter (dot a · ≠ 0)).card| /
          (2 * Nat.card W) := by
  classical
  intro I p q
  have hn y : 0 ≤ q y := by dsimp [q,affine]; split_ifs <;> positivity
  obtain ⟨hp,hq,_⟩ := profiles p q (affine_total V a) (affine_total W b) hn
  have e1 y : q y * |bias p y| = if y ∈ I then (Nat.card W : ℝ)⁻¹ else 0 := by
    simp only [q,p,affine_bias,affine,I,mem_filter,mem_univ,true_and,phase]
    split_ifs <;> simp_all
  have e2 y : q y * bias p y = (Nat.card W : ℝ)⁻¹ *
      ((if y ∈ I ∧ dot a y = 0 then 1 else 0) - (if y ∈ I ∧ dot a y ≠ 0 then 1 else 0)) := by
    simp only [q,p,affine_bias,affine,I,mem_filter,mem_univ,true_and,phase]; split_ifs <;> simp_all
  rw [hp,hq]; simp_rw [e1,e2]; rw [← mul_sum, sum_sub_distrib]; simp only [← sum_filter,
    sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
  have hset (P : Word n → Prop) [DecidablePred P] :
      (univ.filter fun y ↦ y ∈ I ∧ P y) = I.filter P := by ext; simp
  simp_rw [hset]; rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  constructor <;> ring

/-- **Two min-entropy caps in bits.** For independent normalized nonnegative laws on $n$-bit
words with atoms at most $2^{-k}$ and $2^{-l}$ respectively, the TV error with the second word
public is at most half the square root of $2^{n-k-l}$. The bit lengths $k,l$ can be real.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
Theorem 6.18, pp. 179–180, states extraction under a uniform seed. The two independent
min-entropy caps here follow from the special inner-product calculation. -/
theorem entropy_caps (p q : Word n → ℝ) (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1)
    (hpn : ∀ x, 0 ≤ p x) (hqn : ∀ y, 0 ≤ q y) {k l : ℝ}
    (hpk : ∀ x, p x ≤ (2 : ℝ) ^ (-k)) (hql : ∀ y, q y ≤ (2 : ℝ) ^ (-l)) :
    tvDist (sharedMass q (bitLaw p)) (sharedMass q (fun _ _ ↦ 1/2)) ≤ √((2 : ℝ)^(n-k-l)) / 2 := by
  obtain ⟨h₁,h₂,_⟩ := collision_bound p q hp hq hqn hql
  have hc : (∑ x, p x ^ 2) ≤ (2 : ℝ) ^ (-k) := by
    calc
      _ ≤ ∑ x, p x * (2 : ℝ)^(-k) := sum_le_sum fun x _ ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_left (hpk x) (hpn x)
      _ = _ := by rw [← sum_mul, hp, one_mul]
  apply (h₁.trans h₂).trans; apply div_le_div_of_nonneg_right (sqrt_le_sqrt _) (by norm_num)
  rw [sub_eq_add_neg, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; gcongr

end MathlibExt.InformationTheory.WeakSeedInnerProduct
