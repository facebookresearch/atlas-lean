/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NumberField.OrderClassGroup
public import MathlibExt.RingTheory.DedekindDomain.CardUnitsQuotient
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.RamificationInertia.Basic

@[expose] public section

set_option autoImplicit false

/-!
# The number of units of `𝒪_K / f𝒪_K` for a quadratic field

Let `K` be a number field of degree `2` over `ℚ` with ring of integers
`𝒪_K = integralClosure ℤ K`. For a rational prime `p` the ideal `p𝒪_K` has one of three shapes:
it is the product of two distinct primes of norm `p` (`p` splits), it is prime of norm `p²`
(`p` is inert), or it is the square of a prime of norm `p` (`p` ramifies). We record this as the
splitting sign `NumberField.quadraticSplittingSign K p ∈ {1, -1, 0}` and count units:

* `NumberField.normalizedFactors_span_natCast_of_finrank_eq_two`: the three shapes of `p𝒪_K`,
  with the norms of the prime factors, derived from the identity `∑ eᵢ fᵢ = [K : ℚ] = 2`;
* `NumberField.quadraticSplittingSign_eq_one_iff`,
  `NumberField.quadraticSplittingSign_eq_neg_one_iff` and
  `NumberField.quadraticSplittingSign_eq_zero_iff`: the sign detects the three shapes;
* `NumberField.natCard_units_quotient_span_natCast`: for `f ≥ 1`,
  `#(𝒪_K/f𝒪_K)ˣ = f² ∏_{p ∣ f} (1 - 1/p)(1 - χ(p)/p)` with `χ = quadraticSplittingSign K`.

For `K = ℚ(i)` and `f = p` prime this recovers the count of the units of `𝔽_p[T]/(T² + 1)` in
K. Conrad, *The conductor ideal of an order*, Example 5.4 (pp. 16–17).
-/

namespace NumberField

open UniqueFactorizationMonoid

open scoped Classical in
/-- **The splitting sign of a rational prime in a quadratic field.** For a number field $K$ with
ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`) and a natural number $p$, let
$p\mathcal{O}_K = \prod_{\mathfrak{p}} \mathfrak{p}^{e_{\mathfrak{p}}}$ be the prime factorization
(`UniqueFactorizationMonoid.normalizedFactors`). The sign is

* $1$ if $p\mathcal{O}_K$ has exactly two distinct prime factors ($p$ splits);
* $-1$ otherwise, if $p\mathcal{O}_K$ has exactly one prime factor counted with multiplicity, that
  is, $p\mathcal{O}_K$ is prime ($p$ is inert);
* $0$ in all remaining cases.

When $[K : \mathbb{Q}] = 2$ and $p$ is prime the remaining case is exactly
$p\mathcal{O}_K = \mathfrak{p}^2$ ($p$ ramifies); see
`NumberField.normalizedFactors_span_natCast_of_finrank_eq_two` and
`NumberField.quadraticSplittingSign_eq_zero_iff`. The definition makes sense for every number
field and every $p$, where it carries no meaning beyond the above description. -/
noncomputable def quadraticSplittingSign (K : Type*) [Field K] [NumberField K] (p : ℕ) : ℤ :=
  if (normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset.card = 2 then 1
  else if (normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).card = 1 then -1
  else 0

/-- **The splitting sign takes the values $1$, $-1$, $0$.** For every number field $K$ and every
natural number $p$, `NumberField.quadraticSplittingSign K p` is $1$, $-1$ or $0$.

This holds by the definition; the hypotheses $[K : \mathbb{Q}] = 2$ and "$p$ prime" are not needed
and are dropped. That the three values are the splitting types (split, inert, ramified) is
`NumberField.quadraticSplittingSign_eq_one_iff`, `NumberField.quadraticSplittingSign_eq_neg_one_iff`
and `NumberField.quadraticSplittingSign_eq_zero_iff`. -/
theorem quadraticSplittingSign_eq_one_or (K : Type*) [Field K] [NumberField K] (p : ℕ) :
    quadraticSplittingSign K p = 1 ∨ quadraticSplittingSign K p = -1 ∨
      quadraticSplittingSign K p = 0 := by
  unfold quadraticSplittingSign
  split_ifs <;> simp

variable {K : Type*} [Field K] [NumberField K]

private theorem moduleFree : Module.Free ℤ (integralClosure ℤ K) :=
  inferInstanceAs (Module.Free ℤ (𝓞 K))

private theorem moduleFinite : Module.Finite ℤ (integralClosure ℤ K) :=
  inferInstanceAs (Module.Finite ℤ (𝓞 K))

attribute [local instance] moduleFree moduleFinite

private theorem infinite : Infinite (integralClosure ℤ K) :=
  Module.Free.infinite ℤ (integralClosure ℤ K)

attribute [local instance] infinite

private theorem finrank_eq_two (hK : Module.finrank ℚ K = 2) :
    Module.finrank ℤ (integralClosure ℤ K) = 2 :=
  (NumberField.RingOfIntegers.rank K).trans hK

private theorem span_natCast_ne_bot {n : ℕ} (hn : n ≠ 0) :
    Ideal.span {(n : integralClosure ℤ K)} ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact Nat.cast_ne_zero.mpr hn

private theorem absNorm_span_natCast (hK : Module.finrank ℚ K = 2) (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : integralClosure ℤ K)}) = n ^ 2 := by
  rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (integralClosure ℤ K)) n,
    Algebra.norm_algebraMap, finrank_eq_two hK, Int.natAbs_pow, Int.natAbs_natCast]

omit [NumberField K] in
/-- A prime of `𝒪_K` containing the prime `p` lies over `pℤ`. -/
private theorem liesOver_of_natCast_mem {p : ℕ} (hp : p.Prime) {P : Ideal (integralClosure ℤ K)}
    [P.IsPrime] (h : (p : integralClosure ℤ K) ∈ P) : P.LiesOver (Ideal.span {(p : ℤ)}) := by
  have : Fact p.Prime := ⟨hp⟩
  refine (Ideal.liesOver_iff _ _).mpr ?_
  refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.under ℤ P).ne_top ?_
  rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap,
    map_natCast]
  exact h

omit [NumberField K] in
/-- A prime of `𝒪_K` lying over `pℤ` contains `p`. -/
private theorem natCast_mem_of_liesOver {p : ℕ} {P : Ideal (integralClosure ℤ K)}
    [P.LiesOver (Ideal.span {(p : ℤ)})] : (p : integralClosure ℤ K) ∈ P := by
  have h : (p : ℤ) ∈ Ideal.under ℤ P := by
    rw [← Ideal.over_def P (Ideal.span {(p : ℤ)})]
    exact Ideal.mem_span_singleton_self _
  rw [Ideal.under, Ideal.mem_comap, map_natCast] at h
  exact h

/-- Positive integers `e x`, `f x` with `∑ e x * f x = 2` have one of three shapes. -/
private theorem sum_mul_eq_two_cases {α : Type*} [DecidableEq α] (S : Finset α) (e f : α → ℕ)
    (he : ∀ x ∈ S, 0 < e x) (hf : ∀ x ∈ S, 0 < f x) (h : ∑ x ∈ S, e x * f x = 2) :
    (∃ x y, x ≠ y ∧ S = {x, y} ∧ e x = 1 ∧ e y = 1 ∧ f x = 1 ∧ f y = 1) ∨
      (∃ x, S = {x} ∧ e x = 1 ∧ f x = 2) ∨ (∃ x, S = {x} ∧ e x = 2 ∧ f x = 1) := by
  have hle : S.card ≤ 2 := by
    calc S.card = ∑ _x ∈ S, 1 := by simp
      _ ≤ ∑ x ∈ S, e x * f x := Finset.sum_le_sum fun x hx => Nat.mul_pos (he x hx) (hf x hx)
      _ = 2 := h
  obtain hc | hc | hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  · rw [Finset.card_eq_zero] at hc
    simp [hc] at h
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    rw [Finset.sum_singleton] at h
    rcases (Nat.dvd_prime Nat.prime_two).mp ⟨f x, h.symm⟩ with h1 | h1
    · rw [h1, one_mul] at h
      exact Or.inr (Or.inl ⟨x, rfl, h1, h⟩)
    · rw [h1] at h
      exact Or.inr (Or.inr ⟨x, rfl, h1, by omega⟩)
  · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hc
    rw [Finset.sum_pair hxy] at h
    have hx := Nat.mul_pos (he x (by simp)) (hf x (by simp))
    have hy := Nat.mul_pos (he y (by simp)) (hf y (by simp))
    obtain ⟨hex, hfx⟩ := mul_eq_one.mp (show e x * f x = 1 by omega)
    obtain ⟨hey, hfy⟩ := mul_eq_one.mp (show e y * f y = 1 by omega)
    exact Or.inl ⟨x, y, hxy, rfl, hex, hey, hfx, hfy⟩

/-- **Decomposition of a rational prime in a quadratic field.** Let $K$ be a number field with
$[K : \mathbb{Q}] = 2$, with ring of integers $\mathcal{O}_K$ (`integralClosure ℤ K`), and let
$p$ be a prime number. Then the prime factorization of $p\mathcal{O}_K$
(`UniqueFactorizationMonoid.normalizedFactors`, as a multiset) has exactly one of the shapes

* $\{\mathfrak{p}, \mathfrak{q}\}$ with $\mathfrak{p} \neq \mathfrak{q}$ and
  $N(\mathfrak{p}) = N(\mathfrak{q}) = p$ ($p$ splits);
* $\{\mathfrak{p}\}$ with $N(\mathfrak{p}) = p^2$ ($p$ is inert);
* $\{\mathfrak{p}, \mathfrak{p}\}$, i.e. $p\mathcal{O}_K = \mathfrak{p}^2$, with
  $N(\mathfrak{p}) = p$ ($p$ ramifies),

where $N$ is `Ideal.absNorm`. (The shapes are mutually exclusive, as multisets of different
cardinalities or numbers of distinct elements.)

This is the decomposition of $p$ in a quadratic field without the identification of the three
cases by the Kronecker symbol of the discriminant. The proof uses Mathlib's identity
$\sum_{\mathfrak{p} \mid p} e_{\mathfrak{p}} f_{\mathfrak{p}} = [\mathcal{O}_K : \mathbb{Z}] = 2$
(`Ideal.sum_ramification_inertia_eq_finrank`), with $e_{\mathfrak{p}}$ the multiplicity of
$\mathfrak{p}$ in $p\mathcal{O}_K$ and $N(\mathfrak{p}) = p^{f_{\mathfrak{p}}}$. -/
theorem normalizedFactors_span_natCast_of_finrank_eq_two (hK : Module.finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    (∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧
        normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, Q} ∧
        Ideal.absNorm P = p ∧ Ideal.absNorm Q = p) ∨
      (∃ P : Ideal (integralClosure ℤ K),
        normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P} ∧
        Ideal.absNorm P = p ^ 2) ∨
      (∃ P : Ideal (integralClosure ℤ K),
        normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, P} ∧
        Ideal.absNorm P = p) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  have hmap : (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (integralClosure ℤ K)) =
      Ideal.span {(p : integralClosure ℤ K)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  have hne : Ideal.span {(p : integralClosure ℤ K)} ≠ ⊥ := span_natCast_ne_bot hp.ne_zero
  set F := normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) with hF
  have hmem : ∀ P, P ∈ F.toFinset ↔
      P ∈ (Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K) := by
    intro P
    rw [Multiset.mem_toFinset, hF, Ideal.mem_normalizedFactors_iff hne,
      Ideal.span_singleton_le_iff_mem]
    constructor
    · rintro ⟨hP, h⟩
      exact ⟨hP, liesOver_of_natCast_mem hp h⟩
    · rintro ⟨hP, hl⟩
      exact ⟨hP, natCast_mem_of_liesOver⟩
  let : Fintype ((Ideal.span {(p : ℤ)}).primesOver (integralClosure ℤ K)) :=
    Fintype.ofFinset F.toFinset hmem
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)})
    (integralClosure ℤ K)
  rw [← Finset.sum_subtype F.toFinset hmem (fun q => q.ramificationIdx ℤ * q.inertiaDeg ℤ),
    finrank_eq_two hK] at hsum
  have he : ∀ P ∈ F.toFinset, P.ramificationIdx ℤ = F.count P := by
    intro P hP
    have := ((hmem P).1 hP).2
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count
      (Ideal.span {(p : ℤ)}) P (hmap ▸ hne), hmap]
  have hfpos : ∀ P ∈ F.toFinset, 0 < P.inertiaDeg ℤ := by
    intro P hP
    have := ((hmem P).1 hP).1
    exact Ideal.inertiaDeg_pos P ℤ
  have hN : ∀ P ∈ F.toFinset, Ideal.absNorm P = p ^ P.inertiaDeg ℤ := by
    intro P hP
    obtain ⟨h1, h2⟩ := (hmem P).1 hP
    rw [← Ideal.natAbs_pow_inertiaDeg (p : ℤ) P, Int.natAbs_natCast]
  rw [Finset.sum_congr rfl fun P hP => by rw [he P hP]] at hsum
  have hcount : ∀ P ∈ F.toFinset, 0 < F.count P :=
    fun P hP => Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hP)
  have hcard := Multiset.toFinset_sum_count_eq F
  have hmemF : ∀ P, P ∈ F.toFinset → P ∈ F := fun P hP => Multiset.mem_toFinset.mp hP
  rcases sum_mul_eq_two_cases F.toFinset (fun P => F.count P) (fun P => P.inertiaDeg ℤ) hcount
      hfpos hsum with
    ⟨P, Q, hPQ, hS, heP, heQ, hfP, hfQ⟩ | ⟨P, hS, heP, hfP⟩ | ⟨P, hS, heP, hfP⟩
  · refine Or.inl ⟨P, Q, hPQ, ?_, ?_, ?_⟩
    · have hle : ({P, Q} : Multiset (Ideal (integralClosure ℤ K))) ≤ F := by
        rw [Multiset.le_iff_subset (by simp [hPQ])]
        intro x hx
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact hmemF _ (by simp [hS])
      refine (Multiset.eq_of_le_of_card_le hle ?_).symm
      rw [← hcard, hS, Finset.sum_pair hPQ]
      simp [heP, heQ]
    · rw [hN P (by simp [hS]), hfP, pow_one]
    · rw [hN Q (by simp [hS]), hfQ, pow_one]
  · refine Or.inr (Or.inl ⟨P, ?_, ?_⟩)
    · rw [← Multiset.replicate_one, Multiset.eq_replicate]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [← hcard, hS, Finset.sum_singleton]
        exact heP
      · have : b ∈ F.toFinset := Multiset.mem_toFinset.mpr hb
        rwa [hS, Finset.mem_singleton] at this
    · rw [hN P (by simp [hS]), hfP]
  · refine Or.inr (Or.inr ⟨P, ?_, ?_⟩)
    · rw [show ({P, P} : Multiset (Ideal (integralClosure ℤ K))) = Multiset.replicate 2 P from rfl,
        Multiset.eq_replicate]
      refine ⟨?_, fun b hb => ?_⟩
      · rw [← hcard, hS, Finset.sum_singleton]
        exact heP
      · have : b ∈ F.toFinset := Multiset.mem_toFinset.mpr hb
        rwa [hS, Finset.mem_singleton] at this
    · rw [hN P (by simp [hS]), hfP, pow_one]

open scoped Classical in
private theorem sign_eq_of_pair {p : ℕ} {P Q : Ideal (integralClosure ℤ K)} (hPQ : P ≠ Q)
    (hF : normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, Q}) :
    quadraticSplittingSign K p = 1 := by
  unfold quadraticSplittingSign
  rw [hF]
  simp [hPQ]

open scoped Classical in
private theorem sign_eq_of_singleton {p : ℕ} {P : Ideal (integralClosure ℤ K)}
    (hF : normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P}) :
    quadraticSplittingSign K p = -1 := by
  unfold quadraticSplittingSign
  rw [hF]
  simp

open scoped Classical in
private theorem sign_eq_of_double {p : ℕ} {P : Ideal (integralClosure ℤ K)}
    (hF : normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, P}) :
    quadraticSplittingSign K p = 0 := by
  unfold quadraticSplittingSign
  rw [hF]
  simp

/-- **Sign $1$ means $p$ splits.** Let $K$ be a number field with $[K : \mathbb{Q}] = 2$ and ring
of integers $\mathcal{O}_K$, and let $p$ be a prime number. Then
`NumberField.quadraticSplittingSign K p = 1` if and only if the prime factorization of
$p\mathcal{O}_K$ (`UniqueFactorizationMonoid.normalizedFactors`) is $\{\mathfrak{p},
\mathfrak{q}\}$ with $\mathfrak{p} \neq \mathfrak{q}$, i.e.
$p\mathcal{O}_K = \mathfrak{p}\mathfrak{q}$ with distinct primes. -/
theorem quadraticSplittingSign_eq_one_iff (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    quadraticSplittingSign K p = 1 ↔ ∃ P Q : Ideal (integralClosure ℤ K), P ≠ Q ∧
      normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, Q} := by
  refine ⟨fun h => ?_, fun ⟨P, Q, hPQ, hF⟩ => sign_eq_of_pair hPQ hF⟩
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · exact ⟨P, Q, hPQ, hF⟩
  · rw [sign_eq_of_singleton hF] at h
    exact absurd h (by decide)
  · rw [sign_eq_of_double hF] at h
    exact absurd h (by decide)

/-- **Sign $-1$ means $p$ is inert.** Let $K$ be a number field with $[K : \mathbb{Q}] = 2$ and
ring of integers $\mathcal{O}_K$, and let $p$ be a prime number. Then
`NumberField.quadraticSplittingSign K p = -1` if and only if the prime factorization of
$p\mathcal{O}_K$ (`UniqueFactorizationMonoid.normalizedFactors`) is a single prime
$\{\mathfrak{p}\}$, i.e. $p\mathcal{O}_K$ is a prime ideal. -/
theorem quadraticSplittingSign_eq_neg_one_iff (hK : Module.finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    quadraticSplittingSign K p = -1 ↔ ∃ P : Ideal (integralClosure ℤ K),
      normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P} := by
  refine ⟨fun h => ?_, fun ⟨P, hF⟩ => sign_eq_of_singleton hF⟩
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · rw [sign_eq_of_pair hPQ hF] at h
    exact absurd h (by decide)
  · exact ⟨P, hF⟩
  · rw [sign_eq_of_double hF] at h
    exact absurd h (by decide)

/-- **Sign $0$ means $p$ ramifies.** Let $K$ be a number field with $[K : \mathbb{Q}] = 2$ and
ring of integers $\mathcal{O}_K$, and let $p$ be a prime number. Then
`NumberField.quadraticSplittingSign K p = 0` if and only if the prime factorization of
$p\mathcal{O}_K$ (`UniqueFactorizationMonoid.normalizedFactors`) is
$\{\mathfrak{p}, \mathfrak{p}\}$, i.e. $p\mathcal{O}_K = \mathfrak{p}^2$ for a prime
$\mathfrak{p}$. -/
theorem quadraticSplittingSign_eq_zero_iff (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime) :
    quadraticSplittingSign K p = 0 ↔ ∃ P : Ideal (integralClosure ℤ K),
      normalizedFactors (Ideal.span {(p : integralClosure ℤ K)}) = {P, P} := by
  refine ⟨fun h => ?_, fun ⟨P, hF⟩ => sign_eq_of_double hF⟩
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, -, -⟩ | ⟨P, hF, -⟩ | ⟨P, hF, -⟩
  · rw [sign_eq_of_pair hPQ hF] at h
    exact absurd h (by decide)
  · rw [sign_eq_of_singleton hF] at h
    exact absurd h (by decide)
  · exact ⟨P, hF⟩

open scoped Classical in
/-- The local factor at a prime `p`. -/
private theorem prod_normalizedFactors_span_prime (hK : Module.finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    ∏ P ∈ (normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset,
      (1 - 1 / (Ideal.absNorm P : ℚ)) =
      (1 - 1 / (p : ℚ)) * (1 - (quadraticSplittingSign K p : ℚ) / p) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases normalizedFactors_span_natCast_of_finrank_eq_two hK hp with
    ⟨P, Q, hPQ, hF, hP, hQ⟩ | ⟨P, hF, hP⟩ | ⟨P, hF, hP⟩
  · rw [sign_eq_of_pair hPQ hF, hF]
    simp [hPQ, hP, hQ]
  · rw [sign_eq_of_singleton hF, hF]
    simp only [Multiset.toFinset_singleton, Finset.prod_singleton, hP]
    push_cast
    field_simp
    ring
  · rw [sign_eq_of_double hF, hF]
    simp [hP]

omit [NumberField K] in
/-- A prime ideal containing a positive integer `n` contains a prime factor of `n`. -/
private theorem exists_mem_primeFactors_natCast_mem {P : Ideal (integralClosure ℤ K)}
    (hP : P.IsPrime) (n : ℕ) : n ≠ 0 → (n : integralClosure ℤ K) ∈ P →
      ∃ p ∈ n.primeFactors, (p : integralClosure ℤ K) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact fun h => absurd rfl h
  | one =>
    intro _ h
    rw [Nat.cast_one] at h
    exact absurd ((Ideal.eq_top_iff_one P).mpr h) hP.ne_top
  | prime p hp => exact fun _ h => ⟨p, by simp [hp], h⟩
  | mul a b iha ihb =>
    intro hab h
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    rw [Nat.cast_mul] at h
    rcases hP.mem_or_mem h with h | h
    · obtain ⟨p, hp, hpP⟩ := iha ha h
      rw [Nat.mem_primeFactors] at hp
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 b, hab⟩, hpP⟩
    · obtain ⟨p, hp, hpP⟩ := ihb hb h
      rw [Nat.mem_primeFactors] at hp
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 a, hab⟩, hpP⟩

open scoped Classical in
/-- The prime factors of `n𝒪_K` are the prime factors of the `p𝒪_K` for `p ∣ n`. -/
private theorem toFinset_normalizedFactors_span_natCast {n : ℕ} (hn : n ≠ 0) :
    (normalizedFactors (Ideal.span {(n : integralClosure ℤ K)})).toFinset =
      n.primeFactors.biUnion fun p =>
        (normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset := by
  ext P
  simp only [Multiset.mem_toFinset, Finset.mem_biUnion]
  rw [Ideal.mem_normalizedFactors_iff (span_natCast_ne_bot hn), Ideal.span_singleton_le_iff_mem]
  constructor
  · rintro ⟨hP, h⟩
    obtain ⟨p, hp, hpP⟩ := exists_mem_primeFactors_natCast_mem hP n hn h
    refine ⟨p, hp, ?_⟩
    rw [Ideal.mem_normalizedFactors_iff
      (span_natCast_ne_bot (K := K) (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Ideal.span_singleton_le_iff_mem]
    exact ⟨hP, hpP⟩
  · rintro ⟨p, hp, hP⟩
    rw [Ideal.mem_normalizedFactors_iff
      (span_natCast_ne_bot (K := K) (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Ideal.span_singleton_le_iff_mem] at hP
    refine ⟨hP.1, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hP.2

open scoped Classical in
/-- Distinct rational primes have no common prime factor in `𝒪_K`. -/
private theorem pairwiseDisjoint_normalizedFactors (n : ℕ) :
    (n.primeFactors : Set ℕ).PairwiseDisjoint fun p =>
      (normalizedFactors (Ideal.span {(p : integralClosure ℤ K)})).toFinset := by
  intro p hp q hq hpq
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
  rw [Function.onFun, Finset.disjoint_left]
  intro P hPp hPq
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (span_natCast_ne_bot hp'.ne_zero),
    Ideal.span_singleton_le_iff_mem] at hPp
  rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (span_natCast_ne_bot hq'.ne_zero),
    Ideal.span_singleton_le_iff_mem] at hPq
  have hcop : IsCoprime (p : ℤ) (q : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp' hq').mpr hpq)
  obtain ⟨u, v, huv⟩ := hcop.map (Int.castRingHom (integralClosure ℤ K))
  apply hPp.1.ne_top
  rw [Ideal.eq_top_iff_one, ← huv]
  simp only [eq_intCast, Int.cast_natCast]
  exact P.add_mem (P.mul_mem_left u hPp.2) (P.mul_mem_left v hPq.2)

/-- **Number of units of $\mathcal{O}_K/f\mathcal{O}_K$ for a quadratic field.** Let $K$ be a
number field with $[K : \mathbb{Q}] = 2$, with ring of integers $\mathcal{O}_K$
(`integralClosure ℤ K`), and let $f \geq 1$ be an integer. Then the unit group of the finite
ring $\mathcal{O}_K/f\mathcal{O}_K$ has

$$\#\bigl((\mathcal{O}_K/f\mathcal{O}_K)^\times\bigr) = f^2 \prod_{p \mid f}
\left(1 - \frac{1}{p}\right)\left(1 - \frac{\chi(p)}{p}\right)$$

elements, as an identity of rational numbers, where $p$ runs over the prime factors of $f$
(`Nat.primeFactors`) and $\chi(p)$, given by `NumberField.quadraticSplittingSign K p`, is $1$,
$-1$ or $0$ as $p$ splits, is inert or ramifies in $K$.

The proof applies `Ideal.natCard_units_quotient` (the count
$N(\mathfrak{a}) \prod_{\mathfrak{p} \mid \mathfrak{a}} (1 - 1/N(\mathfrak{p}))$, attributed
there to F. Keune, *Number Fields*, 2023, Chapter 6, Exercise 1(iii)) to
$\mathfrak{a} = f\mathcal{O}_K$, of norm $f^2$, and groups the primes $\mathfrak{p} \mid f$ by the
rational prime below them, using the decomposition
`NumberField.normalizedFactors_span_natCast_of_finrank_eq_two`.

For $K = \mathbb{Q}(i)$ and $f = p$ prime this recovers the number $n_p$ of units of
$\mathbb{Z}[i]/p\mathbb{Z}[i] \cong \mathbb{F}_p[T]/(T^2 + 1)$ computed in K. Conrad,
*The conductor ideal of an order*, Example 5.4 (pp. 16–17): for $p = 2$ the ring "has two
units"; for $p > 2$, "$n_p = p^2 - 1 = (p-1)(p+1)$" when $\mathbb{F}_p[T]/(T^2 + 1)$ is a field
and "$n_p = (p-1)^2$" when it is isomorphic to $\mathbb{F}_p \times \mathbb{F}_p$. -/
theorem natCard_units_quotient_span_natCast (hK : Module.finrank ℚ K = 2) (f : ℕ) (hf : 0 < f) :
    (Nat.card ((integralClosure ℤ K) ⧸ Ideal.span {(f : integralClosure ℤ K)})ˣ : ℚ) =
      (f : ℚ) ^ 2 * ∏ p ∈ f.primeFactors,
        ((1 - 1 / (p : ℚ)) * (1 - (quadraticSplittingSign K p : ℚ) / p)) := by
  classical
  rw [Ideal.natCard_units_quotient (span_natCast_ne_bot hf.ne'), absNorm_span_natCast hK,
    toFinset_normalizedFactors_span_natCast hf.ne',
    Finset.prod_biUnion (pairwiseDisjoint_normalizedFactors f)]
  push_cast
  congr 1
  exact Finset.prod_congr rfl fun p hp =>
    prod_normalizedFactors_span_prime hK (Nat.prime_of_mem_primeFactors hp)

end NumberField

end
