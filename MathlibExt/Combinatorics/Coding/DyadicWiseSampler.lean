/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.EquivFin

/-!
# Exactly biased, bounded-wise independent bits

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks to produce t-wise independent bits of
dyadic one-probability p≤1/2 and to improve the fair-bit budget. Here disjoint AND blocks give
the conversion, and thresholded polynomial evaluations give an explicit rounded seed length. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace MathlibExt.Combinatorics.Coding.DyadicWiseSampler

open Finset Polynomial

variable {Ω K I : Type*} {n t b s : ℕ}

/-- **Uniform coordinate restrictions.**
For a generator from a uniform nonempty finite seed to symbols indexed by $I$, every restriction
to at most $k$ distinct indices is uniform: every pair of possible assignments has equally many
preimages. The restriction is indexed by an arbitrary finite label set $J$ of size at most $k$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise starts from bounded-wise uniform randomness.
Here uniformity on restrictions of size at most k is defined by equal seed counts for all
assignments to distinct labels. -/
@[expose] def UniformOn (k : ℕ) (X : Ω → I → K) : Prop :=
  ∀ (J : Type) [Fintype J] (j : J ↪ I), Fintype.card J ≤ k → ∀ u v : J → K,
    Nat.card {z : Ω // (X z ∘ j) = u} = Nat.card {z : Ω // (X z ∘ j) = v}

/-- **Exact biased independence law.**
For a nonempty finite seed space, $t$-wise Bernoulli bits of parameter $p$ give every prescribed
pattern on $s\le t$ distinct indices probability $p^h(1-p)^{s-h}$, where $h$ is its number of
ones. The left side counts the uniform seeds realizing that pattern and divides by all seeds.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise defines p-biased t-wise independence for
binary variables. Here it is stated as the exact probability p^h(1−p)^(s−h) of each prescribed
pattern on s≤t distinct labels. -/
@[expose] def Biased (t : ℕ) (p : ℚ) (X : Ω → I → Bool) : Prop :=
  ∀ (s : ℕ), s ≤ t → ∀ (j : Fin s ↪ I) (u : Fin s → Bool),
    let h := #{i | u i = true}
    (Nat.card {z : Ω // X z ∘ j = u} : ℚ) / Nat.card Ω = p ^ h * (1 - p) ^ (s - h)

private lemma balanced_event {V : Type*} [Finite Ω] [Nonempty Ω] [Fintype V] [Nonempty V]
    (f : Ω → V) (hf : ∀ u v, Nat.card {z // f z = u} = Nat.card {z // f z = v}) (D : Finset V) :
    (Nat.card {z // f z ∈ D} : ℚ) / Nat.card Ω = (D.card : ℚ) / Fintype.card V := by
  classical
  let : Fintype Ω := Fintype.ofFinite _
  let c := Nat.card {z // f z = Classical.arbitrary V}
  have hc v : #{z | f z = v} = c := by
    simpa [c, Nat.card_eq_fintype_card, Fintype.card_subtype] using hf v (Classical.arbitrary V)
  have he (S : Finset V) : #{z | f z ∈ S} = S.card * c := by
    rw [← sum_card_fiberwise_eq_card_filter univ S f]; simp [hc]
  have ht : Fintype.card Ω = Fintype.card V * c := by simpa using he univ
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, he, Nat.card_eq_fintype_card]
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := Ω))
    (by exact_mod_cast Fintype.card_ne_zero (α := V))).mpr
  rw [ht]; push_cast; ring

/-- **Subset thresholding of uniform symbols.**
Given a finite nonempty seed space and alphabet, suppose the symbols on every set of at most
$t$ indices are jointly uniform. Mark each symbol precisely when it belongs to a fixed subset
$E$. The marked bits are $t$-wise independent with one-probability $|E|/|K|$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for dyadically biased independent bits.
Here membership in an arbitrary subset E of a uniform finite alphabet K yields the exact law
with p=|E|/|K| on at most t labels. -/
theorem subset_law [Finite Ω] [Nonempty Ω] [Fintype K] [DecidableEq K] [Nonempty K]
    (X : Ω → I → K) (hX : UniformOn t X) (E : Finset K) :
    Biased t ((E.card : ℚ) / Fintype.card K) (fun z i ↦ decide (X z i ∈ E)) := by
  classical
  intro s hs j u h
  let A (i : Fin s) := if u i then E else Eᶜ
  let D := Fintype.piFinset A
  let f (z : Ω) := X z ∘ j
  have he z : ((fun i ↦ decide (X z i ∈ E)) ∘ j = u) ↔ f z ∈ D := by
    rw [Fintype.mem_piFinset, funext_iff]
    apply forall_congr'; intro i; cases hu : u i <;> simp [A, f, hu]
  rw [Nat.card_congr ((Equiv.refl Ω).subtypeEquiv (q := fun z ↦ f z ∈ D) he)]
  rw [balanced_event f (hX (Fin s) j (by simpa using hs)) D]
  have hcard : D.card = E.card ^ h * (Fintype.card K - E.card) ^ (s - h) := by
    rw [Fintype.card_piFinset]; simp only [A, apply_ite card, card_compl, prod_ite]
    simp only [prod_const]
    congr 2
    have hh := univ.card_filter_add_card_filter_not (fun i ↦ u i = true)
    rw [card_univ, Fintype.card_fin] at hh
    change _ = s - #{i | u i = true}
    omega
  rw [hcard, Fintype.card_fun, Fintype.card_fin]
  push_cast [Nat.cast_sub E.card_le_univ]
  have hq : (Fintype.card K : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh : h ≤ s := (card_le_univ _).trans_eq (Fintype.card_fin s)
  rw [one_sub_div hq, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hh]

/-- **Disjoint AND blocks of fair bits.**
Take $n$ disjoint blocks of $b$ input bits on a nonempty finite uniform seed space. If every
restriction to at most $bt$ bits is uniform, the conjunction of all bits in each block gives
$t$-wise independent outputs of one-probability $2^{-b}$. For $b=0$ the conjunction is true.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks to convert t log₂(1/p)-wise fair bits for
dyadic p≤1/2. Here disjoint b-bit conjunctions give the exact t-wise law with p=2^(−b),
including the separate empty-conjunction case b=0. -/
theorem and_blocks [Finite Ω] [Nonempty Ω] (X : Ω → Fin n × Fin b → Bool)
    (hX : UniformOn (b * t) X) :
    Biased t (1 / (2 : ℚ)^b) (fun z i ↦ decide (∀ l, X z (i,l) = true)) := by
  let Y (z : Ω) (i : Fin n) (l : Fin b) := X z (i,l)
  have hY : UniformOn t Y := by
    intro J _ j hj u v
    let k : J × Fin b ↪ Fin n × Fin b := j.prodMap (Function.Embedding.refl _)
    let eqv (w : J → Fin b → Bool) :
        {z : Ω // Y z ∘ j = w} ≃ {z : Ω // X z ∘ k = Function.uncurry w} :=
      (Equiv.refl Ω).subtypeEquiv (fun z ↦ by
        simp only [funext_iff, Prod.forall, Function.comp_apply, Function.uncurry_apply_pair]
        rfl)
    rw [Nat.card_congr (eqv u), Nat.card_congr (eqv v)]
    exact hX _ k (by simpa [Nat.mul_comm b t] using Nat.mul_le_mul_right b hj) _ _
  let E : Finset (Fin b → Bool) := {fun _ ↦ true}
  have h := subset_law Y hY E
  simpa [E, Y, funext_iff] using h

private noncomputable def ev {K : Type*} [Field K] (t : ℕ) (x : K) : (Fin t → K) →ₗ[K] K :=
  ((leval x).comp (degreeLT K t).subtype).comp (degreeLTEquiv K t).symm.toLinearMap

private lemma eval_uniform {K : Type*} [Field K] [Finite K] (lab : Fin n ↪ K) (t : ℕ) :
    UniformOn t (fun (z : Fin t → K) i ↦ ev t (lab i) z) := by
  classical
  let : Fintype K := Fintype.ofFinite _
  intro J _ j hs u v
  let x (i : J) := lab (j i)
  let E := LinearMap.pi fun i ↦ ev t (x i)
  have onto : Function.Surjective E := by
    intro w
    let f := Lagrange.interpolate univ x w
    have hdeg : f.degree < t :=
      (Lagrange.degree_interpolate_lt w (lab.injective.comp j.injective).injOn).trans_le
        (by exact_mod_cast (show univ.card ≤ t by simpa using hs))
    let P : degreeLT K t := ⟨f, mem_degreeLT.mpr hdeg⟩
    refine ⟨degreeLTEquiv K t P, ?_⟩
    funext i
    change ((degreeLTEquiv K t).symm (degreeLTEquiv K t P)).val.eval (x i) = w i
    rw [LinearEquiv.symm_apply_apply]
    exact Lagrange.eval_interpolate_at_node w (lab.injective.comp j.injective).injOn (mem_univ _)
  change Nat.card {z // E z = u} = Nat.card {z // E z = v}
  exact Nat.card_congr (AddMonoidHom.fiberEquivOfSurjective (f := E.toAddMonoidHom) onto u v)

/-- **Polynomial sampler with a bit-string seed.**
For $n$ distinct labels in a finite field $K$, identify all $t$ polynomial coefficients with a
bit-string seed by a bijection. Evaluate the degree-below-$t$ polynomial at each label and mark
its value when it belongs to $E\subseteq K$. A uniform seed gives uniform coefficients jointly.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks to improve the seed budget for dyadic
biases. Here a uniform bit seed specifies t field coefficients, and membership in a chosen
subset after evaluation at distinct labels defines each output bit. -/
noncomputable def polynomialBits {K : Type*} [Field K] [DecidableEq K] {k : ℕ}
    (seed : (Fin k → Bool) ≃ (Fin t → K)) (lab : Fin n ↪ K) (E : Finset K)
    (z : Fin k → Bool) (i : Fin n) : Bool := decide (ev t (lab i) (seed z) ∈ E)

/-- **Evaluation rule for the generated bit.**
For a field $K$, a seed-to-coefficient bijection, an embedding of the $n$ labels, and a chosen
subset $E$ of $K$, the bit at label $i$ is one exactly when $\sum_{j<t} c_j x_i^j\in E$, where
$x_i$ is its evaluation point and the $c_j$ are the coefficients decoded from the seed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for a short sampler, not a particular
encoding of field elements. Here the bit is written explicitly as a subset-membership test on
the polynomial with seed-specified coefficients. -/
theorem polynomialBits_eq {K : Type*} [Field K] [DecidableEq K] {k : ℕ}
    (seed : (Fin k → Bool) ≃ (Fin t → K)) (lab : Fin n ↪ K) (E : Finset K)
    (z : Fin k → Bool) (i : Fin n) :
    polynomialBits seed lab E z i = true ↔ (∑ j, seed z j * lab i ^ j.val) ∈ E := by
  let P := (degreeLTEquiv K t).symm (seed z)
  have he := eval_eq_sum_degreeLTEquiv P.prop (lab i)
  change decide (P.val.eval (lab i) ∈ E) = true ↔ _
  rw [decide_eq_true_eq, he]
  simp [P]

/-- **Joint law for a thresholded polynomial.**
Over any finite field $K$, take $n$ distinct evaluation points, $t$ coefficients supplied by a
bijection from uniform bit-string seeds, and a subset $E$ of field symbols. On every choice of
$s\le t$ distinct output labels, every pattern with $h$ ones has probability
$(|E|/|K|)^h(1-|E|/|K|)^{s-h}$. This asserts nothing about more than $t$ labels.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for exact t-wise dyadically biased bits.
Here polynomial interpolation gives the full pattern law on at most t distinct labels for any
marked subset of the field, with bias equal to its relative size. -/
theorem polynomial_law {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (seed : (Fin k → Bool) ≃ (Fin t → K)) (lab : Fin n ↪ K) (E : Finset K) :
    Biased t ((E.card : ℚ) / Fintype.card K) (polynomialBits seed lab E) := by
  let Y (z : Fin t → K) (i : Fin n) := ev t (lab i) z
  apply subset_law (fun z ↦ Y (seed z)) _ E
  intro J _ j hj u v
  let transport (a : J → K) :
      {z // Y (seed z) ∘ j = a} ≃ {c // Y c ∘ j = a} :=
    seed.subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Nat.card_congr (transport u), Nat.card_congr (transport v)]
  exact eval_uniform lab t J j hj u v

/-- **Dyadically biased independence from a short uniform seed.**
For natural $n,t,b$, put $m=\max(b,\lceil\log_2 n\rceil)$, using height zero for $n=0$.
A generator on exactly $mt$ independent fair bits produces $n$ bits with one-probability
$p=2^{-b}$ and the product law on every set of at most $t$ distinct labels. For $b>0$ use the
field of order $2^m$ and a subset of size $2^{m-b}$; at $b=0$ all outputs can simply be true.
No time bound is asserted for choosing the label, seed and field representations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§5.4, Exercise 5.14(4), pp. 106–107; The exercise asks for a budget of t(1+max(log₂(1/p),log₂
n)) fair bits at dyadic p≤1/2. Here exactly t max(b,⌈log₂ n⌉) bits suffice for p=2^(−b), with
separate all-true output at b=0; no implementation time is established. -/
theorem exists_sampler (n t b : ℕ) :
    let m := max b (Nat.clog 2 n)
    ∃ X : (Fin (m * t) → Bool) → Fin n → Bool, Biased t (1 / (2 : ℚ) ^ b) X := by
  classical
  intro m
  by_cases hb : b = 0
  · let X (_ : Fin (m*t) → Bool) (_ : Fin n) := ()
    have hh : UniformOn t X := by intros J _ j hj u v; rw [Subsingleton.elim u v]
    refine ⟨fun _ _ ↦ true, ?_⟩
    simpa only [hb, pow_zero, div_one, card_univ, Fintype.card_unit, Nat.cast_one, mem_univ,
      decide_true] using subset_law X hh (univ : Finset Unit)
  · let K := GaloisField 2 m
    let : Fintype K := Fintype.ofFinite _
    have hbm : b ≤ m := le_max_left ..
    have hc : Fintype.card K = 2 ^ m := Fintype.card_eq_nat_card.trans
      (GaloisField.card 2 m (by omega))
    have hn : n ≤ 2 ^ m := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right ..)
    let lab : Fin n ↪ K := (Function.Embedding.nonempty_of_card_le (by simpa [hc] using hn)).some
    let seed : (Fin (m * t) → Bool) ≃ (Fin t → K) := Fintype.equivOfCardEq (by simp [hc, pow_mul])
    obtain ⟨E, _, hE⟩ := exists_subset_card_eq (s := (univ : Finset K))
      (show 2 ^ (m - b) ≤ univ.card by
        rw [card_univ, hc]; exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    refine ⟨polynomialBits seed lab E, ?_⟩
    have hp : (E.card : ℚ) / Fintype.card K = 1 / (2 : ℚ)^b := by
      rw [hE, hc, Nat.cast_pow, Nat.cast_pow]
      push_cast
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      rw [← pow_add, Nat.sub_add_cancel hbm, one_mul]
    rw [← hp]; exact polynomial_law seed lab E

end MathlibExt.Combinatorics.Coding.DyadicWiseSampler
