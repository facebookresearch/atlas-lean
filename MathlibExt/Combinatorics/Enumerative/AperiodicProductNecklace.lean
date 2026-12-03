/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FieldSimp
import MathlibExt.Combinatorics.Enumerative.PeriodicTupleProductCount
import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbitPeriod

/-!
# Aperiodic necklaces with product in a conjugation-closed set

For a finite group `G`, a conjugation-closed subset `K` of `G`, and `n > 0`, this file counts the
rotation orbits of size `n` whose ordered tuple product lies in `K`. Taking `K = {1}` gives the
aperiodic identity-product count. For each divisor `k` of `n`, the file also counts the orbits of
size `k` whose tuples have product one. Möbius inversion turns fixed-period counts into exact-period
counts, and each orbit of size `k` contributes `k` tuples.

## References

* Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 16, p. 11 (identity product),
  Corollary 18, pp. 12–13 (exact period), and Theorem 24, p. 21 (conjugation-closed sets).
  The argument uses the least-period partition (Lemma 14), Möbius inversion (Lemma 17), and the
  fixed-period counts (Lemmas 13 and 23). The exponent $n/d$ in Theorem 24 agrees with
  arXiv:2405.08937v4, Theorem 8.5; the misprint $n$ occurs in the journal's Theorem 22.
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf
  https://arxiv.org/abs/2405.08937v4
* Victor Shoup, *A Computational Introduction to Number Theory and Algebra*, Cambridge University
  Press, 2005, Theorem 2.18, p. 30 (Möbius inversion; the journal cites the second edition's
  Theorem 2.39 in its proof of Theorem 16). https://www.shoup.net/ntb/ntb-v1.pdf
* The identity-product case in `card_identityProduct_period_eq_sum_smallestPeriod`
  (https://github.com/facebookresearch/atlas-lean/pull/7043) uses the same stratification by
  `Function.minimalPeriod`. `TupleRotationOrbitPeriod` states the partition for a general
  rotation-invariant tuple predicate so both developments can share it. This proof does not import
  that pull request.
-/

namespace MetaMathlibExt

open Function
open scoped ArithmeticFunction.Moebius

private theorem prod_mem_of_comp_finRotate {G : Type*} [Group G] {K : Set G}
    (hK : ∀ g k, k ∈ K → g * k * g⁻¹ ∈ K) {n : ℕ} {x : Fin n → G}
    (hx : (List.ofFn x).prod ∈ K) : (List.ofFn (x ∘ finRotate n)).prod ∈ K := by
  cases n with
  | zero => simpa using hx
  | succ n =>
    have hrot : x ∘ finRotate (n + 1) = Fin.snoc (fun i => x i.succ) (x 0) := by
      rw [Fin.snoc_eq_cons_rotate]
      exact congrArg (fun y : Fin (n + 1) → G => y ∘ finRotate (n + 1))
        (Fin.cons_self_tail x).symm
    rw [hrot, List.ofFn_succ', List.prod_concat, Fin.snoc_last]
    simp_rw [Fin.snoc_castSucc]
    rw [List.ofFn_succ, List.prod_cons] at hx
    simpa using hK (x 0)⁻¹ _ hx

-- Count orbits by first inverting the fixed-period counts and then counting the fibers
-- of the map taking a tuple of least period `k` to its rotation orbit.
private theorem ncard_tupleRotationOrbit_eq_sum_moebius {α : Type*} [Finite α] {n : ℕ}
    (p : (Fin n → α) → Prop) (hp : ∀ x, p x → p (x ∘ finRotate n)) (k : ℕ) (hk : 0 < k) :
    (Set.ncard {O : Set (Fin n → α) | ∃ x, p x ∧
        O = tupleRotationOrbit x ∧ O.ncard = k} : ℚ) =
      (1 / k : ℚ) * ∑ d ∈ k.divisors, (μ (k / d) : ℚ) *
        (Set.ncard {x : Fin n → α | p x ∧ x ∘ ⇑((finRotate n) ^ d) = x} : ℚ) := by
  classical
  let := Fintype.ofFinite α
  let rotate (x : Fin n → α) := x ∘ finRotate n
  have hrotate (m : ℕ) (x : Fin n → α) : rotate^[m] x = x ∘ ⇑((finRotate n) ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  let P (d : ℕ) := {x : Fin n → α | p x ∧ minimalPeriod rotate x = d}
  let A (d : ℕ) := {x : Fin n → α | p x ∧ IsPeriodicPt rotate d x}
  let N := {O : Set (Fin n → α) | ∃ x, p x ∧
    O = tupleRotationOrbit x ∧ O.ncard = k}
  have hinj : Injective rotate := fun _ _ h => (finRotate n).surjective.injective_comp_right h
  have hperiod (x : Fin n → α) : x ∈ periodicPts rotate := hinj.mem_periodicPts x
  have horbit (x : Fin n → α) : tupleRotationOrbit x = {y | y ∈ periodicOrbit rotate x} := by
    ext y
    simp only [mem_tupleRotationOrbit_iff, Set.mem_ofPred_eq,
      mem_periodicOrbit_iff (hperiod x), hrotate,
      eq_comm]
  have hvalid : Set.MapsTo rotate {x | p x} {x | p x} := fun x hx => hp x hx
  have htotal : (P k).ncard = N.ncard * k := by
    let s := (Set.toFinite (P k)).toFinset
    let t := (Set.toFinite N).toFinset
    have hmaps : (↑s : Set (Fin n → α)).MapsTo tupleRotationOrbit t := by
      intro x hx
      have hx' : x ∈ P k := (Set.toFinite (P k)).mem_toFinset.mp hx
      exact (Set.toFinite N).mem_toFinset.mpr
        ⟨x, hx'.1, rfl, (ncard_tupleRotationOrbit_eq_minimalPeriod x).trans hx'.2⟩
    rw [Set.ncard_eq_toFinset_card (P k) (Set.toFinite _), Finset.card_eq_sum_card_fiberwise hmaps,
      Set.ncard_eq_toFinset_card N (Set.toFinite _)]
    refine Finset.sum_const_nat fun O hO => ?_
    have hO' : O ∈ N := (Set.toFinite N).mem_toFinset.mp hO
    obtain ⟨x, hx, rfl, hcard⟩ := hO'
    refine Eq.trans ?_ hcard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext y
    simp only [s, P, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hy⟩
      rw [← hy]
      exact self_mem_tupleRotationOrbit y
    · intro hy
      obtain ⟨m, rfl⟩ := mem_tupleRotationOrbit_iff.mp hy
      rw [← hrotate]
      refine ⟨⟨hvalid.iterate m hx, ?_⟩, ?_⟩
      · rw [minimalPeriod_apply_iterate (hperiod x)]
        exact (ncard_tupleRotationOrbit_eq_minimalPeriod x).symm.trans hcard
      · rw [horbit, horbit, periodicOrbit_apply_iterate_eq (hperiod x)]
  let f (d : ℕ) : ℚ := (P d).ncard
  let g (d : ℕ) : ℚ := (A d).ncard
  have hsum (k : ℕ) (hk : 0 < k) : (∑ d ∈ k.divisors, f d) = g k := by
    have hsplit := card_periodic_comp_finRotate_eq_sum_minimalPeriod
      p hp k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsplit
    dsimp only [f, g]
    exact_mod_cast hsplit
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hsum k hk
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a d => (μ a : ℚ) * g d)] at hinv
  have htotalQ : f k = (N.ncard : ℚ) * k := by
    dsimp only [f]
    exact_mod_cast htotal
  change (N.ncard : ℚ) = _
  calc
    _ = (1 / k : ℚ) * f k := by
      rw [htotalQ]
      field_simp
    _ = _ := by
      rw [← hinv]
      simp only [g, A, IsPeriodicPt, IsFixedPt, hrotate]

/-- **Counting aperiodic necklaces with product in a conjugation-closed set.** Let $G$ be a
finite group, let $K \subseteq G$ satisfy $g c g^{-1} \in K$ for all $g \in G$ and $c \in K$, and
let $n \ge 1$. For an $n$-tuple $x = (x_0, \dots, x_{n-1}) \in G^n$ let its rotation orbit be the
set of its cyclic rotations $(x_m, x_{m+1}, \dots, x_{m+n-1})$, $m \ge 0$, with indices taken mod
$n$. Then the number of rotation orbits with exactly $n$ elements of tuples $x$ with
$x_0 x_1 \cdots x_{n-1} \in K$ is

$$\frac{1}{n} \sum_{d \mid n} \mu(n/d) \, \#\{a \in G : a^{n/d} \in K\} \, |G|^{d-1},$$

where $\mu$ is the Möbius function.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 24
(`jis-2026-26.4.6-thm-24`). -/
public theorem aperiodic_productInNecklace_count (G : Type*) [Group G] [Fintype G]
    (K : Set G) (hK : ∀ g k, k ∈ K → g * k * g⁻¹ ∈ K) (n : ℕ) (hn : 0 < n) :
    (Set.ncard {O : Set (Fin n → G) | ∃ x, (List.ofFn x).prod ∈ K ∧
        O = tupleRotationOrbit x ∧ O.ncard = n} : ℚ) =
      (1 / n : ℚ) * ∑ d ∈ n.divisors, (μ (n / d) : ℚ) *
        (Set.ncard {a : G | a ^ (n / d) ∈ K} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
  rw [ncard_tupleRotationOrbit_eq_sum_moebius
    (fun x : Fin n → G => (List.ofFn x).prod ∈ K) (fun _ => prod_mem_of_comp_finRotate hK) n hn]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [card_productIn_period G K hK n d hn (Nat.mem_divisors.mp hd).1]
  push_cast
  rw [mul_assoc]

/-- **Counting aperiodic necklaces with identity product.** Let $G$ be a finite group and
$n \ge 1$. For an $n$-tuple $x = (x_0, \dots, x_{n-1}) \in G^n$ let its rotation orbit be the set
of its cyclic rotations $(x_m, x_{m+1}, \dots, x_{m+n-1})$, $m \ge 0$, with indices taken mod
$n$. Then the number of rotation orbits with exactly $n$ elements of tuples $x$ with
$x_0 x_1 \cdots x_{n-1} = 1$ is

$$\frac{1}{n} \sum_{d \mid n} \mu(n/d) \, r_{n/d}(G) \, |G|^{d-1},$$

where $\mu$ is the Möbius function and $r_k(G)$ is the number of $g \in G$ with $g^k = 1$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 16
(`jis-2026-26.4.6-thm-16`). -/
public theorem aperiodic_identityProductNecklace_count (G : Type*) [Group G] [Fintype G]
    [DecidableEq G] (n : ℕ) (hn : 0 < n) :
    (Set.ncard {O : Set (Fin n → G) | ∃ x, (List.ofFn x).prod = 1 ∧
        O = tupleRotationOrbit x ∧ O.ncard = n} : ℚ) =
      (1 / n : ℚ) * ∑ d ∈ n.divisors, (μ (n / d) : ℚ) *
        (Fintype.card {g : G // g ^ (n / d) = 1} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
  have hK : ∀ g k : G, k ∈ ({1} : Set G) → g * k * g⁻¹ ∈ ({1} : Set G) := by
    intro g k hk
    rw [Set.mem_singleton_iff] at hk ⊢
    simp [hk]
  have h := aperiodic_productInNecklace_count G {1} hK n hn
  simp only [Set.mem_singleton_iff] at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  have hcard : Set.ncard {g : G | g ^ (n / d) = 1} =
      Fintype.card {g : G // g ^ (n / d) = 1} :=
    Nat.card_eq_fintype_card
  rw [hcard]

/-- **Identity-product necklaces with a given smallest period.** Let $G$ be a finite group, let
$n \ge 1$ and let $k$ be a divisor of $n$. The number of rotation orbits of size $k$ of $n$-tuples
$(x_1, \dots, x_n) \in G^n$ with $x_1 x_2 \cdots x_n = 1$ (identity-product $n$-necklaces of
smallest period $k$) is
$$\frac{1}{k} \sum_{d \mid k} \mu(k/d)\, N(n/d)\, |G|^{d-1},$$
where $\mu$ is the Möbius function and $N(e)$ is the number of $g \in G$ with $g^e = 1$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Corollary 18
(`jis-2026-26.4.6-cor-18`). -/
public theorem identityProductNecklace_count_smallestPeriod (G : Type*) [Group G]
    [Fintype G] [DecidableEq G] (n k : ℕ) (hn : 0 < n) (hk : k ∣ n) :
    (Set.ncard {O : Set (Fin n → G) | ∃ x, (List.ofFn x).prod = 1 ∧
        O = tupleRotationOrbit x ∧ O.ncard = k} : ℚ) =
      (1 / k : ℚ) * ∑ d ∈ k.divisors, (μ (k / d) : ℚ) *
        (Fintype.card {g : G // g ^ (n / d) = 1} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
  have hk₀ := Nat.pos_of_dvd_of_pos hk hn
  have hrot (x : Fin n → G) (hx : (List.ofFn x).prod = 1) :
      (List.ofFn (x ∘ finRotate n)).prod = 1 := by
    simpa only [Set.mem_singleton_iff] using
      prod_mem_of_comp_finRotate (K := {1}) (x := x) (fun g a ha => by simp_all)
        (Set.mem_singleton_iff.mpr hx)
  rw [ncard_tupleRotationOrbit_eq_sum_moebius _ hrot k hk₀]
  congr 1
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [card_identityProduct_period G n d hn ((Nat.mem_divisors.mp hd).1.trans hk)]
  push_cast
  rw [mul_assoc]

end MetaMathlibExt
