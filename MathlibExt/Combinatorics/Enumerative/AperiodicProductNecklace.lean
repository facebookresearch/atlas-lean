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
import MathlibExt.Logic.Equiv.Fin.Rotate

/-!
# Aperiodic necklaces with product in a conjugation-closed set

For a finite group `G`, a conjugation-closed subset `K` of `G`, and `n > 0`, this file counts the
rotation orbits of size `n` whose ordered tuple product lies in `K`. Such tuples are partitioned
by their least period. Möbius inversion converts the fixed-period counts into the exact-period
count, and every orbit of full size contributes `n` tuples to that count. Taking `K = {1}` gives
the aperiodic identity-product count.

## References

* Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
  Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 16, p. 11 (identity product),
  and Theorem 24, p. 21 (conjugation-closed sets), and
  arXiv:2405.08937v4, Theorem 8.5. Both give the exponent $n/d$ in the power-counting factor;
  the misprint $n$ occurs instead in the journal's Theorem 22. The argument uses the least-period
  partition (Lemma 14), Möbius inversion (Lemma 17), and the fixed-period count (Lemma 23).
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
  classical
  let rotate (x : Fin n → G) := x ∘ finRotate n
  have hrotate (m : ℕ) (x : Fin n → G) : rotate^[m] x = x ∘ ⇑((finRotate n) ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  let P (d : ℕ) := {x : Fin n → G | (List.ofFn x).prod ∈ K ∧ minimalPeriod rotate x = d}
  let A (d : ℕ) := {x : Fin n → G | (List.ofFn x).prod ∈ K ∧ IsPeriodicPt rotate d x}
  let N := {O : Set (Fin n → G) | ∃ x, (List.ofFn x).prod ∈ K ∧
    O = tupleRotationOrbit x ∧ O.ncard = n}
  have hpow : finRotate n ^ n = 1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
    exact finRotate_pow_succ k
  have hperiod (x : Fin n → G) : x ∈ periodicPts rotate := by
    refine mk_mem_periodicPts hn ?_
    change rotate^[n] x = x
    rw [hrotate, hpow]
    rfl
  have horbit (x : Fin n → G) : tupleRotationOrbit x = {y | y ∈ periodicOrbit rotate x} := by
    ext y
    simp only [tupleRotationOrbit, Set.mem_ofPred_eq, mem_periodicOrbit_iff (hperiod x), hrotate,
      eq_comm]
  have hvalid : Set.MapsTo rotate {x | (List.ofFn x).prod ∈ K} {x | (List.ofFn x).prod ∈ K} :=
    fun _ hx => prod_mem_of_comp_finRotate hK hx
  have htotal : (P n).ncard = N.ncard * n := by
    let s := (Set.toFinite (P n)).toFinset
    let t := (Set.toFinite N).toFinset
    have hmaps : (↑s : Set (Fin n → G)).MapsTo tupleRotationOrbit t := by
      intro x hx
      have hx' : x ∈ P n := (Set.toFinite (P n)).mem_toFinset.mp hx
      exact (Set.toFinite N).mem_toFinset.mpr
        ⟨x, hx'.1, rfl, (ncard_tupleRotationOrbit_eq_minimalPeriod x).trans hx'.2⟩
    rw [Set.ncard_eq_toFinset_card (P n) (Set.toFinite _), Finset.card_eq_sum_card_fiberwise hmaps,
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
    · rintro ⟨m, rfl⟩
      rw [← hrotate]
      refine ⟨⟨hvalid.iterate m hx, ?_⟩, ?_⟩
      · rw [minimalPeriod_apply_iterate (hperiod x)]
        exact (ncard_tupleRotationOrbit_eq_minimalPeriod x).symm.trans hcard
      · rw [horbit, horbit, periodicOrbit_apply_iterate_eq (hperiod x)]
  let f (d : ℕ) : ℚ := (P d).ncard
  let g (d : ℕ) : ℚ := (A d).ncard
  have hsum (k : ℕ) (hk : 0 < k) : (∑ d ∈ k.divisors, f d) = g k := by
    have hsplit := card_periodic_comp_finRotate_eq_sum_minimalPeriod
      (fun x : Fin n → G => (List.ofFn x).prod ∈ K) (fun x hx => hvalid (x := x) hx) k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hsplit
    dsimp only [f, g]
    exact_mod_cast hsplit
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (f := f) (g := g)).mp hsum n hn
  rw [Nat.sum_divisorsAntidiagonal' (f := fun a d => (μ a : ℚ) * g d)] at hinv
  have htotalQ : (f n : ℚ) = (N.ncard : ℚ) * n := by
    dsimp only [f]
    exact_mod_cast htotal
  change (N.ncard : ℚ) = _
  calc
    _ = (1 / n : ℚ) * f n := by
      rw [htotalQ]
      field_simp
    _ = _ := by
      rw [← hinv]
      congr 1
      refine Finset.sum_congr rfl fun d hd => ?_
      have hg : g d = (Set.ncard {a : G | a ^ (n / d) ∈ K} : ℚ) *
          (Fintype.card G : ℚ) ^ (d - 1) := by
        dsimp only [g, A, IsPeriodicPt, IsFixedPt]
        simp_rw [hrotate]
        exact_mod_cast card_productIn_period G K hK n d hn (Nat.mem_divisors.mp hd).1
      rw [hg, mul_assoc]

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

end MetaMathlibExt
