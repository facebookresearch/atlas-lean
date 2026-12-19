/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Averaging with pairwise independent affine samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and Theorem 3.30, pp. 68–71; the book derives sampling from pairwise
independence; the exact affine parameters and variance bound are derived here. -/

namespace InformationTheory.AffineSampler

open Finset Module

/-- **Uniform finite mean.** For a real observable on a nonempty finite type, sum its values
and divide by the type's cardinality. Applied to a zero-one indicator this is event probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, pp. 68–69; bounds deviation from expectation; here expectation on a
uniform finite type is written as an arithmetic mean. -/
@[expose] public noncomputable def mean {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

private lemma reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    mean (fun a ↦ f (e a)) = mean f := by rw [mean, mean, e.sum_comp, Fintype.card_congr e]

private lemma factor {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    mean (fun p : A × B ↦ f p.1 * g p.2) = mean f * mean g := by
  simp only [mean, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, Fintype.card_prod, Nat.cast_mul]
  ring_nf

private lemma const_mean {A : Type*} [Fintype A] [Nonempty A] (r : ℝ) :
    mean (fun _ : A ↦ r) = r := by
  rw [mean, sum_const, card_univ, nsmul_eq_mul]; field_simp

private lemma first {A B : Type*} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℝ) :
    mean (fun p : A × B ↦ f p.1) = mean f := by
  simpa only [mul_one, const_mean] using factor f (fun _ : B ↦ (1 : ℝ))

private lemma centered {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    mean (fun a ↦ f a - mean f) = 0 := by
  rw [mean, sum_sub_distrib, sub_div, ← mean, ← mean, const_mean, sub_self]

private lemma mean_sum {A I : Type*} [Fintype A] [Fintype I] (f : I → A → ℝ) :
    mean (fun a ↦ ∑ i, f i a) = ∑ i, mean (f i) := by simp only [mean, ← sum_div]; rw [sum_comm]

private lemma mean_div {A : Type*} [Fintype A] (f : A → ℝ) (r : ℝ) :
    mean (fun a ↦ f a / r) = mean f / r := by simp only [mean, ← sum_div]; ring

private noncomputable def pairMap {K : Type*} [Field K] {x y : K} (h : x ≠ y) : K × K ≃ K × K where
  toFun u := (u.1 * x + u.2, u.1 * y + u.2)
  invFun p := ((p.1 - p.2) / (x - y), p.1 - (p.1 - p.2) / (x - y) * x)
  left_inv u := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring
  right_inv p := by ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring

private abbrev Bits (s : ℕ) := Fin s → Bool
private def splitBits (a b : ℕ) : Bits (a+b) ≃ Bits a × Bits b :=
  (finSumFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

/-- **Number of bits per field element.** For $m$ output bits and $t$ queries, choose
$s=\max(1,m,\lceil\log_2 t\rceil)$, using the natural ceiling logarithm (zero at $t=0$).
The complete affine seed uses two such blocks of bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Theorem 3.30, p. 71; states an asymptotic randomness bound; here each of two field
coefficients uses s=max(1,m,⌈log₂t⌉) bits, including degenerate widths. -/
@[expose] public def width (m t : ℕ) := max 1 (max m (Nat.clog 2 t))

private abbrev K (m t : ℕ) := GaloisField 2 (width m t)
@[instance_reducible] private noncomputable def fieldFintype (m t : ℕ) : Fintype (K m t) :=
  Fintype.ofFinite _
attribute [local instance] fieldFintype
private lemma pos_width (m t : ℕ) : 0 < width m t := lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..)
private lemma output_le (m t : ℕ) : m ≤ width m t := (le_max_left ..).trans (le_max_right ..)

private noncomputable def repr (m t : ℕ) : K m t ≃ Bits (width m t) :=
  let s := width m t
  let b := (finBasis (ZMod 2) (K m t)).reindex
    (finCongr (GaloisField.finrank 2 (pos_width m t).ne'))
  b.equivFun.toEquiv.trans ((Equiv.refl (Fin s)).arrowCongr
    ((ZMod.finEquiv 2).symm.toEquiv.trans finTwoEquiv))

private noncomputable def seed (m t : ℕ) : Bits (2 * width m t) ≃ K m t × K m t :=
  let s := width m t
  ((finCongr (two_mul s)).arrowCongr (Equiv.refl Bool)).trans
    ((splitBits s s).trans ((repr m t).symm.prodCongr (repr m t).symm))

private noncomputable def projection (m t : ℕ) : K m t ≃ Bits m × Bits (width m t - m) :=
  (repr m t).trans (((finCongr (Nat.add_sub_of_le (output_le m t)).symm).arrowCongr
    (Equiv.refl Bool)).trans (splitBits ..))

private noncomputable def nodes (m t : ℕ) : Fin t ↪ K m t :=
  let s := width m t
  let h : t ≤ 2 ^ s := (Nat.le_pow_clog (by decide : 1 < 2) t).trans (Nat.pow_le_pow_right
    (by decide) ((le_max_right ..).trans (le_max_right ..)))
  (Fin.castLEEmb h).trans (((finCongr (GaloisField.card 2 s (pos_width m t).ne')).symm).trans
    (Finite.equivFin (K m t)).symm).toEmbedding

/-- **Seeded affine sampling points.** Given $m,t$, split $2s$ seed bits into $a,b$ over
$\mathbb F_{2^s}$, using a fixed binary basis and $s=\max(1,m,\lceil\log_2 t\rceil)$.
For query $i<t$ return the first $m$ basis bits of $a x_i+b$ at the $i$-th distinct node.
No query depends on the values returned by the sampled function.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Theorem 3.30, p. 71; uses pairwise-independent samples; here two binary-encoded field
coefficients generate projected affine evaluations at distinct nodes. -/
public noncomputable def sample (m t : ℕ) (u : Fin (2 * width m t) → Bool) (i : Fin t) :
    Fin m → Bool :=
  (projection m t ((seed m t u).1 * nodes m t i + (seed m t u).2)).1

private lemma proj_mean {m t : ℕ} (g : Bits m → ℝ) :
    mean (fun x : K m t ↦ g ((projection m t x).1)) = mean g :=
  (reindex (projection m t) (fun p ↦ g p.1)).trans (first g)

/-- **Uniform marginals and independent pairs.** For the $2s$ fair seed bits of the affine
sampler on $m$ output bits with $t$ queries, each sample integrates any real observable $g$
exactly as uniform $m$ bits do. At distinct query indices the mean of $g$ times $h$ factors
as the product of their uniform means. This does not assert independence of triples.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28 and Theorem 3.30, pp. 68–71; the book uses uniform pairwise-independent
samples; here the affine seed realizes the marginal and pair identities, not triple
independence. -/
public theorem pair_law (m t : ℕ) (g h : (Fin m → Bool) → ℝ) :
    (∀ i, mean (fun u ↦ g (sample m t u i)) = mean g) ∧
    ∀ i j, i ≠ j → mean (fun u ↦ g (sample m t u i) * h (sample m t u j)) = mean g * mean h := by
  let G (x : K m t) := g ((projection m t x).1)
  let H (x : K m t) := h ((projection m t x).1)
  constructor
  · intro i
    let p := (Equiv.refl (K m t)).prodShear (fun a ↦ Equiv.addLeft (a * nodes m t i))
    let e := ((seed m t).trans p).trans (Equiv.prodComm ..)
    exact (reindex e (fun z ↦ G z.1)).trans ((first G).trans (proj_mean g))
  · intro i j hij
    let e := (seed m t).trans (pairMap ((nodes m t).injective.ne hij))
    exact (reindex e (fun z ↦ G z.1 * H z.2)).trans ((factor G H).trans
      (congrArg₂ (· * ·) (proj_mean g) (proj_mean h)))

/-- **Estimate from the nonadaptive sample.** For a seed of $2s$ bits, return the arithmetic
average of the $t$ values of the real observable $f$ on the sampler's $m$-bit query points.
The statistical guarantees below use $t>0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, (3.3), and Theorem 3.30, p. 71; the sampler averages f at t queries;
here those queries are generated nonadaptively from the affine seed. -/
@[expose] public noncomputable def estimate {m : ℕ} (t : ℕ) (f : (Fin m → Bool) → ℝ)
    (u : Fin (2 * width m t) → Bool) : ℝ := (∑ i, f (sample m t u i)) / t

/-- **Exact moments of the affine sample average.** For any real function $f$ on $m$ bits and
$t>0$, the average of the estimates over all $2s$-bit seeds is the uniform mean $μ$ of $f$.
Its variance is the uniform mean of $(f-μ)^2$ divided by $t$. No boundedness assumption on
$f$ is needed for these finite identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, pp. 68–69, and Theorem 3.30, p. 71; the proof sums variances under
pairwise independence; here an affine sample mean has variance Var(f)/t for any real f. -/
public theorem moments {m t : ℕ} (ht : 0 < t) (f : (Fin m → Bool) → ℝ) :
    mean (estimate t f) = mean f ∧ mean (fun u ↦ (estimate t f u - mean f)^2) =
      mean (fun a ↦ (f a - mean f)^2) / t := by
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  let g (a : Bits m) := f a - mean f
  let X (i : Fin t) (u : Bits (2 * width m t)) := g (sample m t u i)
  let V := mean (fun a ↦ g a ^ 2)
  have hc (i j : Fin t) : mean (fun u ↦ X i u * X j u) = if i = j then V else 0 := by
    by_cases h : i = j
    · subst j; simpa only [X, ← sq, ite_true] using (pair_law m t (fun a ↦ g a ^ 2) g).1 i
    · rw [ite_eq_right h]; exact ((pair_law m t g g).2 i j h).trans (by rw [centered f, zero_mul])
  have hdev (u) : estimate t f u - mean f = (∑ i, X i u) / t := by
    simp only [estimate, X, g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ ht']
  constructor
  · change mean (fun u ↦ (∑ i, f (sample m t u i)) / t) = _
    rw [mean_div, mean_sum (fun i u ↦ f (sample m t u i))]
    simp only [(pair_law m t f f).1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · simp only [hdev, div_pow, sq (∑ _, _), sum_mul_sum]
    rw [mean_div, mean_sum (fun i u ↦ ∑ j, X i u * X j u)]
    simp only [mean_sum (fun j u ↦ X _ u * X j u), hc, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change _ * V / _ = V / _
    field_simp

private lemma variance_le {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) : mean (fun a ↦ (f a - mean f)^2) ≤ 1/4 := by
  let μ := mean f
  have h (a : A) : (f a - μ)^2 ≤ (1 - 2*μ) * f a + μ^2 := by
    have := mul_nonneg (hf a).1 (sub_nonneg.mpr (hf a).2); nlinarith
  apply le_trans (div_le_div_of_nonneg_right (sum_le_sum (fun a _ ↦ h a)) (by positivity))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, add_div, mul_div_assoc,
    ← mean, mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero (α := A))]
  change (1 - 2*μ) * μ + μ^2 ≤ _
  nlinarith [sq_nonneg (μ - 1/2)]

/-- **Two-sided tail bound over the actual binary seeds.** For $m$ output bits, $t>0$ queries,
$ε>0$ and any $f$ valued in $[0,1]$, the fraction of the $2^{2s}$ seeds whose estimate differs
from the uniform mean by at least $ε$ is at most $1/(4tε^2)$, where $s$ is the field width.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Proposition 3.28, pp. 68–69; gives 1/(tε²) for [0,1]-valued variables; the sharper
1/(4tε²) and its application to the actual affine seeds are proved here. -/
public theorem tail {m t : ℕ} (ht : 0 < t) (f : (Fin m → Bool) → ℝ)
    (hf : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ((univ.filter fun u ↦ ε ≤ |estimate t f u - mean f|).card : ℝ) / 2^(2 * width m t) ≤
      1 / (4 * t * ε^2) := by
  classical
  let B := univ.filter fun u ↦ ε ≤ |estimate t f u - mean f|
  let Z (u) := estimate t f u - mean f
  have hb : (B.card : ℝ) * ε^2 ≤ ∑ u, Z u ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans (sum_le_sum fun u hu ↦ (sq_le_sq₀ he.le (abs_nonneg _)).mpr (mem_filter.mp hu).2)
    simpa only [sq_abs] using sum_le_sum_of_subset_of_nonneg (f := fun u ↦ |Z u|^2)
      (filter_subset ..) (fun u _ _ ↦ sq_nonneg _)
  have hc : (Fintype.card (Bits (2 * width m t)) : ℝ) = 2^(2 * width m t) := by simp [Bits]
  have hv := (moments ht f).2.trans_le
    (div_le_div_of_nonneg_right (variance_le f hf) (by positivity))
  change (∑ u, Z u ^ 2) / Fintype.card (Bits (2 * width m t)) ≤ _ at hv
  rw [hc] at hv
  have hn : (0 : ℝ) < 2^(2 * width m t) := by positivity
  have h := hb.trans ((div_le_iff₀ hn).mp hv)
  change B.card / (2^(2 * width m t) : ℝ) ≤ _
  apply (div_le_div_iff₀ hn (by positivity)).mpr
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  field_simp at h
  nlinarith

/-- **Finite sample and seed budget.** For $m$ output bits and positive tolerances $δ,ε$, use
$t=\lceil1/(δε^2)\rceil$ queries and a uniformly chosen seed consisting of exactly
$2\max(1,m,\lceil\log_2 t\rceil)$ bits. For every function on $m$ bits taking values in
$[0,1]$, the fraction of seeds with absolute error at least $ε$ is at most $δ$. The sample
count is positive. These are seed and query counts, not a bound on evaluation time.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, p. 70 and Theorem 3.30, p. 71; the book uses t=1/(δε²) before rounding and asymptotic
seed length. Here t=⌈1/(δε²)⌉ and 2max(1,m,⌈log₂t⌉) bits suffice. -/
public theorem sufficient {m : ℕ} {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (f : (Fin m → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    let t := ⌈1 / (δ * ε^2)⌉₊
    let s := max 1 (max m (Nat.clog 2 t))
    0 < t ∧ ((univ.filter fun u : Fin (2 * s) → Bool ↦ ε ≤ |estimate t f u - mean f|).card : ℝ) /
      2^(2 * s) ≤ δ := by
  intro t s
  have ht : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have h := (div_le_iff₀ (by positivity : 0 < δ * ε^2)).mp (Nat.le_ceil (1 / (δ * ε^2)))
  change 1 ≤ (t : ℝ) * (δ * ε^2) at h
  refine ⟨ht, (tail ht f hf he).trans ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  nlinarith

/-- **Upper tail for the affine estimate.** For $m$ output bits,
$δ,ε>0$ and $t=\lceil1/(δε^2)\rceil$, form the affine estimate using the $2s$ seed bits,
where $s=\max(1,m,\lceil\log_2 t\rceil)$. For any $[0,1]$-valued observable on $m$ bits,
at most a $δ$ fraction of seeds yield a value strictly above its uniform mean plus $ε$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, (3.3), and Theorem 3.30, p. 71; the book requires Pr[estimate>μ+ε]≤δ;
here the affine sampler meets it with the stated rounded budgets. -/
public theorem averaging_sampler {m : ℕ} {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε)
    (f : (Fin m → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    let t := ⌈1 / (δ * ε^2)⌉₊
    ((univ.filter fun u ↦ mean f + ε < estimate t f u).card : ℝ) / 2^(2 * width m t) ≤ δ := by
  intro t
  apply le_trans _ (sufficient hd he f hf).2
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro u hu
  have hu' := (mem_filter.mp hu).2
  apply mem_filter.mpr ⟨mem_univ _, ?_⟩
  exact (show ε ≤ estimate t f u - mean f by linarith).trans (le_abs_self _)

end InformationTheory.AffineSampler
