/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.RingTheory.Trace.Basic
public import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbit
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.PeriodicTupleProductCount
import MathlibExt.Combinatorics.Enumerative.TotientWeightedDivisorSum
import MathlibExt.Combinatorics.Enumerative.TupleRotationOrbitPeriod
import MathlibExt.FieldTheory.Finite.NormalBasisTraceZero
import MathlibExt.FieldTheory.FiniteFieldNormalBasis
import MathlibExt.FieldTheory.NormalBasisFrobeniusRotation
import MathlibExt.Logic.Equiv.Fin.Rotate

/-!
# Remaining necklace counts and finite-field correspondences

Proves the remaining four statements from Darij Grinberg and Peter Mao, *Necklaces over a Group
with Identity Product*, Journal of Integer Sequences 29 (2026), Article 26.4.6 (arXiv:2405.08937):

* `card_identityProduct_period_eq_sum_smallestPeriod` (Lemma 14): partitions period-`k`
  identity-product `n`-tuples by their smallest positive period `d ∣ k`.
* `productInNecklace_count` (Theorem 22): counts rotation orbits of `n`-tuples with product in a
  conjugation-closed set `K ⊆ G` for `n ≥ 1`.
* `card_traceZero_conjClasses_size_eq` (Proposition 32): equates full-size Galois orbits of
  trace-zero elements in a degree-`n` extension `K / F` of finite fields with full-size rotation
  orbits of zero-sum `n`-tuples over `F`.
* `card_monic_irreducible_nextCoeff_zero` (Corollary 35): equates monic irreducible degree-`n`
  polynomials over a finite field `F` with vanishing `X^{n-1}` coefficient with full-size rotation
  orbits of zero-sum `n`-tuples over `F`, for `n ≥ 1`.
-/

set_option autoImplicit false

namespace MetaMathlibExt

@[expose] public section

open Function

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

private theorem ncard_period_eq_sum_smallestPeriod {α : Type*} [Finite α] {n : ℕ}
    (p : (Fin n → α) → Prop) (k : ℕ) (hk : 0 < k) :
    Set.ncard {x : Fin n → α | p x ∧ x ∘ ⇑((finRotate n) ^ k) = x} =
      ∑ d ∈ k.divisors, Set.ncard {x : Fin n → α | p x ∧
        x ∘ ⇑((finRotate n) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate n) ^ l) ≠ x} := by
  classical
  let rotate (x : Fin n → α) := x ∘ finRotate n
  have hrotate (m : ℕ) (x : Fin n → α) : rotate^[m] x = x ∘ ⇑((finRotate n) ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  have hmin_iff (x : Fin n → α) (d : ℕ) (hd : 0 < d) :
      minimalPeriod rotate x = d ↔
        (x ∘ ⇑((finRotate n) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate n) ^ l) ≠ x) := by
    constructor
    · rintro rfl
      refine ⟨?_, fun l hl hlt => ?_⟩
      · rw [← hrotate]; exact iterate_minimalPeriod
      · rw [← hrotate]; exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hlt
    · rintro ⟨hd_eq, hmin⟩
      have hper : IsPeriodicPt rotate d x := by rw [IsPeriodicPt, IsFixedPt, hrotate]; exact hd_eq
      have hdvd : minimalPeriod rotate x ∣ d := hper.minimalPeriod_dvd
      have hpos : 0 < minimalPeriod rotate x :=
        minimalPeriod_pos_of_mem_periodicPts ⟨d, hd, hper⟩
      have hle : minimalPeriod rotate x ≤ d := Nat.le_of_dvd hd hdvd
      rcases hle.lt_or_eq with hlt | heq
      · exfalso
        exact hmin (minimalPeriod rotate x) hpos hlt
          (by rw [← hrotate]; exact iterate_minimalPeriod)
      · exact heq
  let S := {x : Fin n → α | p x ∧ x ∘ ⇑((finRotate n) ^ k) = x}
  let P (d : ℕ) := {x : Fin n → α | p x ∧
    x ∘ ⇑((finRotate n) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate n) ^ l) ≠ x}
  have hfinS : S.Finite := Set.toFinite S
  have hfinP (d : ℕ) : (P d).Finite := Set.toFinite (P d)
  rw [Set.ncard_eq_toFinset_card S hfinS]
  have heq : hfinS.toFinset = k.divisors.biUnion (fun d => (hfinP d).toFinset) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors, S, P,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpx, hxk⟩
      have hper : IsPeriodicPt rotate k x := by rw [IsPeriodicPt, IsFixedPt, hrotate]; exact hxk
      refine ⟨minimalPeriod rotate x, ⟨hper.minimalPeriod_dvd, hk.ne'⟩, hpx, ?_⟩
      have hpos : 0 < minimalPeriod rotate x :=
        minimalPeriod_pos_of_mem_periodicPts ⟨k, hk, hper⟩
      exact (hmin_iff x (minimalPeriod rotate x) hpos).mp rfl
    · rintro ⟨d, ⟨hdvd, -⟩, hpx, hxd, hmin⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd hk
      have hper : IsPeriodicPt rotate d x := by rw [IsPeriodicPt, IsFixedPt, hrotate]; exact hxd
      have hperk : IsPeriodicPt rotate k x := hper.trans_dvd hdvd
      exact ⟨hpx, by rw [← hrotate]; exact hperk⟩
  rw [heq, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun d _ => (Set.ncard_eq_toFinset_card (P d) (hfinP d)).symm
  · intro d₁ hd₁ d₂ hd₂ hne
    change Disjoint ((hfinP d₁).toFinset) ((hfinP d₂).toFinset)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.Finite.mem_toFinset] at hx₁ hx₂
    have h1 : minimalPeriod rotate x = d₁ :=
      (hmin_iff x d₁ (Nat.pos_of_mem_divisors hd₁)).mpr hx₁.2
    have h2 : minimalPeriod rotate x = d₂ :=
      (hmin_iff x d₂ (Nat.pos_of_mem_divisors hd₂)).mpr hx₂.2
    exact hne (h1.symm.trans h2)

-- Keep the `[Fintype G]` hypothesis of the wanted statement.
set_option linter.unusedFintypeInType false in
/-- **Splitting periodic identity-product tuples by smallest period.** Let $G$ be a finite
group, $n$ a natural number and $k \ge 1$. Say that $x = (x_0, \dots, x_{n-1}) \in G^n$ has
period $l$ if $x_{i+l} = x_i$ for all $i$, with indices taken mod $n$. Let $A_k$ be the set of
tuples $x$ with $x_0 x_1 \cdots x_{n-1} = 1$ and period $k$, and for $d \ge 1$ let $P_d$ be the
set of tuples $x$ with $x_0 x_1 \cdots x_{n-1} = 1$ that have period $d$ but no period $l$ with
$0 < l < d$. Then $|A_k| = \sum_{d \mid k} |P_d|$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Lemma 14, with `A_k`, `P_k` as in
equation (9) of the arXiv text (`jis-2026-26.4.6-lem-14`). -/
public theorem card_identityProduct_period_eq_sum_smallestPeriod (G : Type*) [Group G]
    [Fintype G] (n k : ℕ) (hk : 0 < k) :
    Set.ncard {x : Fin n → G | (List.ofFn x).prod = 1 ∧ x ∘ ⇑((finRotate n) ^ k) = x} =
      ∑ d ∈ k.divisors, Set.ncard {x : Fin n → G | (List.ofFn x).prod = 1 ∧
        x ∘ ⇑((finRotate n) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate n) ^ l) ≠ x} :=
  ncard_period_eq_sum_smallestPeriod (fun x : Fin n → G => (List.ofFn x).prod = 1) k hk

/-- **Counting necklaces with product in a conjugation-closed set.** Let $G$ be a finite group,
let $K \subseteq G$ be closed under conjugation ($g k g^{-1} \in K$ for all $g \in G$ and
$k \in K$), and let $n \ge 1$. The number of rotation orbits of $n$-tuples
$(x_1, \dots, x_n) \in G^n$ with $x_1 x_2 \cdots x_n \in K$ ($K$-product $n$-necklaces) is
$$\frac{1}{n} \sum_{d \mid n} \varphi(n/d)\, N_K(n/d)\, |G|^{d-1},$$
where $\varphi$ is Euler's totient function and $N_K(e)$ is the number of $a \in G$ with
$a^e \in K$.

The printed Theorem 22 has $N_K(n)$ in place of $N_K(n/d)$; the arXiv text (Theorem 8.3) has
$n/d$, and the printed formula fails for $G = S_3$, $K = \{1\}$, $n = 2$ ($5$ necklaces against
$14$).

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Theorem 22
(`jis-2026-26.4.6-thm-22`). -/
public theorem productInNecklace_count (G : Type*) [Group G] [Fintype G] (K : Set G)
    (hK : ∀ g k, k ∈ K → g * k * g⁻¹ ∈ K) (n : ℕ) (hn : 0 < n) :
    (Set.ncard {O : Set (Fin n → G) | ∃ x, (List.ofFn x).prod ∈ K ∧
        O = tupleRotationOrbit x} : ℚ) =
      (1 / n : ℚ) * ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) *
        (Set.ncard {a : G | a ^ (n / d) ∈ K} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
  classical
  let p : (Fin n → G) → Prop := fun x => (List.ofFn x).prod ∈ K
  have hp : ∀ x, p x → p (x ∘ finRotate n) := fun _ hx => prod_mem_of_comp_finRotate hK hx
  let rotate (x : Fin n → G) := x ∘ finRotate n
  have hrotate (m : ℕ) (x : Fin n → G) : rotate^[m] x = x ∘ ⇑((finRotate n) ^ m) :=
    iterate_comp_finRotate (entries := id) (fun _ => rfl) m x
  have hinj : Injective rotate := fun _ _ h => (finRotate n).surjective.injective_comp_right h
  have hperiod (x : Fin n → G) : x ∈ periodicPts rotate := hinj.mem_periodicPts x
  have hpow : (finRotate n) ^ n = 1 := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact finRotate_pow_succ m'
  let P (d : ℕ) := {x : Fin n → G | p x ∧
    x ∘ ⇑((finRotate n) ^ d) = x ∧ ∀ l, 0 < l → l < d → x ∘ ⇑((finRotate n) ^ l) ≠ x}
  let A (d : ℕ) := {x : Fin n → G | p x ∧ x ∘ ⇑((finRotate n) ^ d) = x}
  let N (d : ℕ) := {O : Set (Fin n → G) | ∃ x, p x ∧ O = tupleRotationOrbit x ∧ O.ncard = d}
  let Nall := {O : Set (Fin n → G) | ∃ x, p x ∧ O = tupleRotationOrbit x}
  have hP_eq (d : ℕ) (hd : 0 < d) : P d = {x : Fin n → G | p x ∧ minimalPeriod rotate x = d} := by
    ext x
    simp only [P, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hpx, hxd, hmin⟩
      have hper : IsPeriodicPt rotate d x := by rw [IsPeriodicPt, IsFixedPt, hrotate]; exact hxd
      have hpos : 0 < minimalPeriod rotate x :=
        minimalPeriod_pos_of_mem_periodicPts ⟨d, hd, hper⟩
      have hle : minimalPeriod rotate x ≤ d := Nat.le_of_dvd hd hper.minimalPeriod_dvd
      rcases hle.lt_or_eq with hlt | heq
      · exact (hmin _ hpos hlt (by rw [← hrotate]; exact iterate_minimalPeriod)).elim
      · exact ⟨hpx, heq⟩
    · rintro ⟨hpx, rfl⟩
      refine ⟨hpx, ?_, fun l hl hlt => ?_⟩
      · rw [← hrotate]; exact iterate_minimalPeriod
      · rw [← hrotate]; exact not_isPeriodicPt_of_pos_of_lt_minimalPeriod hl.ne' hlt
  have hvalid : Set.MapsTo rotate {x | p x} {x | p x} := fun x hx => hp x hx
  have hfiber (d : ℕ) (hd : 0 < d) : (P d).ncard = (N d).ncard * d := by
    rw [hP_eq d hd]
    let Q := {x : Fin n → G | p x ∧ minimalPeriod rotate x = d}
    let s := (Set.toFinite Q).toFinset
    let t := (Set.toFinite (N d)).toFinset
    have hmaps : (↑s : Set (Fin n → G)).MapsTo tupleRotationOrbit t := by
      intro x hx
      have hx' : x ∈ Q := (Set.toFinite Q).mem_toFinset.mp hx
      exact (Set.toFinite (N d)).mem_toFinset.mpr
        ⟨x, hx'.1, rfl, (ncard_tupleRotationOrbit_eq_minimalPeriod x).trans hx'.2⟩
    rw [Set.ncard_eq_toFinset_card Q (Set.toFinite _), Finset.card_eq_sum_card_fiberwise hmaps,
      Set.ncard_eq_toFinset_card (N d) (Set.toFinite _)]
    refine Finset.sum_const_nat fun O hO => ?_
    have hO' : O ∈ N d := (Set.toFinite (N d)).mem_toFinset.mp hO
    obtain ⟨x, hx, rfl, hcard⟩ := hO'
    refine Eq.trans ?_ hcard
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext y
    simp only [s, Q, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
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
      · ext w
        simp only [mem_tupleRotationOrbit_iff]
        constructor
        · rintro ⟨r, rfl⟩
          refine ⟨m + r, ?_⟩
          rw [pow_add, Equiv.Perm.coe_mul, ← Function.comp_assoc, hrotate]
        · rintro ⟨r, rfl⟩
          have hlt : m < (m / n + 1) * n := by
            have h1 := Nat.div_add_mod m n
            have h2 := Nat.mod_lt m hn
            nlinarith
          let q := (m / n + 1) * n - m
          have hmq : m + q = (m / n + 1) * n := by dsimp [q]; omega
          refine ⟨q + r, ?_⟩
          rw [hrotate, Function.comp_assoc, ← Equiv.Perm.coe_mul, ← pow_add, ← add_assoc, hmq,
            pow_add, pow_mul', hpow, one_pow, one_mul]
  have hNall : Nall.ncard = ∑ d ∈ n.divisors, (N d).ncard := by
    have hfinAll : Nall.Finite := Set.toFinite Nall
    have hfinN (d : ℕ) : (N d).Finite := Set.toFinite (N d)
    rw [Set.ncard_eq_toFinset_card Nall hfinAll]
    have heq : hfinAll.toFinset = n.divisors.biUnion (fun d => (hfinN d).toFinset) := by
      ext O
      simp only [Set.Finite.mem_toFinset, Finset.mem_biUnion, Nat.mem_divisors, Nall, N,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨(tupleRotationOrbit x).ncard, ⟨?_, hn.ne'⟩, x, hx, rfl, rfl⟩
        rw [ncard_tupleRotationOrbit_eq_minimalPeriod x]
        have hper : IsPeriodicPt rotate n x := by
          rw [IsPeriodicPt, IsFixedPt, hrotate, hpow]
          rfl
        exact hper.minimalPeriod_dvd
      · rintro ⟨d, -, x, hx, rfl, -⟩
        exact ⟨x, hx, rfl⟩
    rw [heq, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun d _ => (Set.ncard_eq_toFinset_card (N d) (hfinN d)).symm
    · intro d₁ _ d₂ _ hne
      change Disjoint ((hfinN d₁).toFinset) ((hfinN d₂).toFinset)
      rw [Finset.disjoint_left]
      intro O h1 h2
      rw [Set.Finite.mem_toFinset] at h1 h2
      obtain ⟨_, _, _, h1'⟩ := h1
      obtain ⟨_, _, _, h2'⟩ := h2
      exact hne (h1'.symm.trans h2')
  let f : ℕ → ℚ := fun d => ((P d).ncard : ℚ)
  let g : ℕ → ℚ := fun d => ((A d).ncard : ℚ)
  have hfg : ∀ k, 0 < k → g k = ∑ d ∈ k.divisors, f d := by
    intro k hk
    dsimp [f, g]
    exact_mod_cast ncard_period_eq_sum_smallestPeriod p k hk
  have htot := sum_div_mul_eq_sum_totient_mul f g hfg n hn
  have hlhs : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℚ) * f d = (n : ℚ) * (Nall.ncard : ℚ) := by
    rw [hNall, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
    dsimp [f]
    rw [hfiber d hdpos, Nat.cast_mul, ← mul_assoc, mul_comm ((n / d : ℕ) : ℚ), mul_assoc]
    have hmul : ((n / d : ℕ) : ℚ) * (d : ℚ) = (n : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    rw [hmul, mul_comm]
  have hrhs :
      ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) * g d =
        ∑ d ∈ n.divisors, (Nat.totient (n / d) : ℚ) *
          (Set.ncard {a : G | a ^ (n / d) ∈ K} : ℚ) * (Fintype.card G : ℚ) ^ (d - 1) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    dsimp [g, A]
    rw [card_productIn_period G K hK n d hn hdvd, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  rw [hlhs, hrhs] at htot
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [← htot]
  field_simp [hn0]
  rfl

section FiniteField

variable (F K : Type*) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]

set_option linter.unusedFintypeInType false in
private theorem image_tupleRotationOrbit_eq_range_aux (n : ℕ) (hn : Module.finrank F K = n)
    (β : K) (hβ : LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))))
    (a : Fin n → F) :
    let e : (Fin n → F) → K := fun b => ∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))
    e '' tupleRotationOrbit a = Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
  let e : (Fin n → F) → K := fun b => ∑ i, b i • β ^ (Fintype.card F ^ (i : ℕ))
  have hrot := (normalBasisMap_bijective_frobenius F K n hn β hβ).2
  have hstep (a : Fin n → F) : e (a ∘ ⇑(finRotate n)) = σ⁻¹ (e a) := by
    apply σ.injective
    rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
    change e (a ∘ ⇑(finRotate n)) ^ Fintype.card F = e a
    simpa only [e, Function.comp_assoc, Equiv.self_comp_symm,
      Function.comp_id] using hrot (a ∘ ⇑(finRotate n))
  have hiter (a : Fin n → F) (m : ℕ) :
      e (a ∘ ⇑(finRotate n ^ m)) = (σ⁻¹ ^ m) (e a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (finRotate n), Equiv.Perm.coe_mul, ← Function.comp_assoc, hstep, ih,
        pow_succ', AlgEquiv.mul_apply]
  ext z
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨m, rfl⟩ := mem_tupleRotationOrbit_iff.mp hb
    exact ⟨σ⁻¹ ^ m, (hiter a m).symm⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨i, hi⟩ := hσ.surjective τ⁻¹
    change σ ^ (i : ℕ) = τ⁻¹ at hi
    refine ⟨_, mem_tupleRotationOrbit_iff.mpr ⟨(i : ℕ), rfl⟩, ?_⟩
    change e (a ∘ ⇑(finRotate n ^ (i : ℕ))) = τ (e a)
    rw [hiter, inv_pow, hi, inv_inv]

set_option linter.unusedFintypeInType false in
private theorem exists_frobenius_normalBasis_aux (n : ℕ) (hn : Module.finrank F K = n) :
    ∃ β : K, LinearIndependent F (fun i : Fin n => β ^ (Fintype.card F ^ (i : ℕ))) := by
  classical
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic F K
  have hσ : Function.Bijective (fun i : Fin n => σ ^ (i : ℕ)) := by
    subst n
    exact FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow F K
  obtain ⟨β, hβ⟩ := exists_normalBasis_finiteField F K
  refine ⟨β, ?_⟩
  simpa only [Function.comp_def, AlgEquiv.coe_pow, σ,
    FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] using
    hβ.comp (fun i : Fin n => σ ^ (i : ℕ)) hσ.injective

-- Keep the finite-field hypotheses of the wanted statement.
set_option linter.unusedFintypeInType false in
/-- **Trace-zero Galois orbits of full size and aperiodic zero-sum necklaces.** Let $K$ be a
finite field extension of a finite field $F$ and $n = [K : F]$. For $z \in K$ let its Galois
orbit be the set of all $\sigma(z)$ with $\sigma$ an automorphism of $K$ fixing $F$, and for
$a = (a_0, \dots, a_{n-1}) \in F^n$ let its rotation orbit be the set of its cyclic rotations
$(a_m, a_{m+1}, \dots, a_{m+n-1})$, $m \ge 0$, with indices taken mod $n$. The number of Galois
orbits with exactly $n$ elements of elements $z \in K$ with $\operatorname{Tr}_{K/F}(z) = 0$
equals the number of rotation orbits with exactly $n$ elements of tuples $a \in F^n$ with
$a_0 + a_1 + \dots + a_{n-1} = 0$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Proposition 32
(`jis-2026-26.4.6-prop-32`). -/
public theorem card_traceZero_conjClasses_size_eq (n : ℕ)
    (hn : Module.finrank F K = n) :
    Set.ncard {O : Set K | ∃ z, Algebra.trace F K z = 0 ∧
        O = Set.range (fun σ : K ≃ₐ[F] K => σ z) ∧ O.ncard = n} =
      Set.ncard {O : Set (Fin n → F) | ∃ a, ∑ i, a i = 0 ∧ O = tupleRotationOrbit a ∧
        O.ncard = n} := by
  classical
  obtain ⟨β, hβ'⟩ := exists_frobenius_normalBasis_aux F K n hn
  have hbij := (normalBasisMap_bijective_frobenius F K n hn β hβ').1
  let e : (Fin n → F) ≃ K := Equiv.ofBijective _ hbij
  have htrace (a : Fin n → F) : (∑ i, a i) = 0 ↔ Algebra.trace F K (e a) = 0 :=
    normalBasisMap_sum_eq_zero_iff_trace F K n hn β hβ' a
  have horbit (a : Fin n → F) :
      e '' tupleRotationOrbit a = Set.range (fun τ : K ≃ₐ[F] K => τ (e a)) :=
    image_tupleRotationOrbit_eq_range_aux F K n hn β hβ' a
  symm
  refine Set.BijOn.ncard_eq (f := Set.image (⇑e))
    ⟨?_, (Set.image_injective.mpr e.injective).injOn, ?_⟩
  · rintro _ ⟨a, ha, rfl, hcard⟩
    refine ⟨e a, (htrace a).mp ha, horbit a, ?_⟩
    rw [Set.ncard_image_of_injective _ e.injective, hcard]
  · rintro _ ⟨z, hz, rfl, hcard⟩
    obtain ⟨a, rfl⟩ := e.surjective z
    refine ⟨tupleRotationOrbit a, ⟨a, (htrace a).mpr hz, rfl, ?_⟩, horbit a⟩
    rw [← Set.ncard_image_of_injective (tupleRotationOrbit a) e.injective, horbit a]
    exact hcard

-- Keep the finite-field hypotheses of the wanted statement.
set_option linter.unusedFintypeInType false in
/-- **Monic irreducible polynomials with vanishing second coefficient.** Let $F$ be a finite
field and $n \ge 1$. For $a = (a_0, \dots, a_{n-1}) \in F^n$ let its rotation orbit be the set
of its cyclic rotations $(a_m, a_{m+1}, \dots, a_{m+n-1})$, $m \ge 0$, with indices taken mod
$n$. The number of monic irreducible polynomials of degree $n$ over $F$ whose coefficient of
$X^{n-1}$ is $0$ equals the number of rotation orbits with exactly $n$ elements of tuples
$a \in F^n$ with $a_0 + a_1 + \dots + a_{n-1} = 0$.

Source: Darij Grinberg and Peter Mao, *Necklaces over a Group with Identity Product*,
Journal of Integer Sequences 29 (2026), Article 26.4.6, Corollary 35
(`jis-2026-26.4.6-cor-35`). -/
public theorem card_monic_irreducible_nextCoeff_zero (n : ℕ) (hn : 0 < n) :
    Set.ncard {p : Polynomial F | p.Monic ∧ Irreducible p ∧ p.natDegree = n ∧
        p.coeff (n - 1) = 0} =
      Set.ncard {O : Set (Fin n → F) | ∃ a, ∑ i, a i = 0 ∧ O = tupleRotationOrbit a ∧
        O.ncard = n} := by
  classical
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero F p).resolve_right (by
    intro h0
    have := CharP.char_ne_zero_of_finite F p
    exact this h0)⟩
  have : NeZero n := ⟨hn.ne'⟩
  let L := FiniteField.Extension F p n
  let : Fintype L := Fintype.ofFinite L
  have hfinrank : Module.finrank F L = n := FiniteField.finrank_extension F p n
  rw [← card_traceZero_conjClasses_size_eq F L n hfinrank]
  -- For any `z : L`, its Galois orbit equals the root set of `minpoly F z` in `L`,
  -- so its size equals `(minpoly F z).natDegree`.
  have horbit_card (z : L) :
      (Set.range (fun σ : L ≃ₐ[F] L => σ z)).ncard = (minpoly F z).natDegree := by
    have hsplit : ((minpoly F z).map (algebraMap F L)).Splits :=
      Normal.splits (inferInstance : Normal F L) z
    have hsep : ((minpoly F z).map (algebraMap F L)).Separable :=
      Polynomial.Separable.map (Algebra.IsSeparable.isSeparable F z)
    have hnodup : ((minpoly F z).map (algebraMap F L)).roots.Nodup :=
      Polynomial.nodup_roots hsep
    have hset : Set.range (fun σ : L ≃ₐ[F] L => σ z) =
        {w : L | w ∈ ((minpoly F z).map (algebraMap F L)).roots} := by
      ext w
      simp only [Set.mem_range, Set.mem_ofPred_eq, Polynomial.mem_roots
        (Polynomial.map_ne_zero (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)))]
      constructor
      · rintro ⟨σ, rfl⟩
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
          Polynomial.aeval_algEquiv, AlgHom.comp_apply, minpoly.aeval, map_zero]
      · intro hw
        rw [Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def] at hw
        have hmin : minpoly F w = minpoly F z :=
          (minpoly.eq_of_irreducible_of_monic
            (minpoly.irreducible (Algebra.IsIntegral.isIntegral z))
            hw (minpoly.monic (Algebra.IsIntegral.isIntegral z))).symm
        exact (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp hmin
    rw [hset]
    have hcard_roots :
        ((minpoly F z).map (algebraMap F L)).roots.card = (minpoly F z).natDegree := by
      rw [← hsplit.natDegree_eq_card_roots, Polynomial.natDegree_map]
    rw [← hcard_roots, ← Multiset.toFinset_card_of_nodup hnodup]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp
  have htrace_coeff (z : L) (hdeg : (minpoly F z).natDegree = n) :
      Algebra.trace F L z = -((minpoly F z).coeff (n - 1)) := by
    let pb0 := IntermediateField.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := F) z)
    have hsub : (IntermediateField.adjoin F ({z} : Set L)).toSubmodule = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      change Module.finrank F ↥(IntermediateField.adjoin F ({z} : Set L)) = Module.finrank F L
      rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := F) z), hdeg,
        hfinrank]
    have htop : IntermediateField.adjoin F ({z} : Set L) = ⊤ := by
      ext w
      change w ∈ (IntermediateField.adjoin F ({z} : Set L)).toSubmodule ↔ w ∈ (⊤ : Submodule F L)
      rw [hsub]
    let e : IntermediateField.adjoin F ({z} : Set L) ≃ₐ[F] L :=
      (IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv
    let pb : PowerBasis F L := pb0.map e
    have hgen : pb.gen = z := by
      simp [pb, pb0, e]
    have htr := PowerBasis.trace_gen_eq_nextCoeff_minpoly pb
    rw [hgen, Polynomial.nextCoeff_of_natDegree_pos (hdeg.symm ▸ hn), hdeg] at htr
    exact htr
  -- Bijection `O ↦ minpoly F z` (for `z ∈ O`) between full-size trace-zero orbits and
  -- monic irreducible degree-`n` polynomials with vanishing `(n - 1)`-th coefficient.
  symm
  let f : Set L → Polynomial F := fun O =>
    if h : O.Nonempty then minpoly F h.some else 0
  have hf_orbit (z : L) : f (Set.range (fun σ : L ≃ₐ[F] L => σ z)) = minpoly F z := by
    have hne : (Set.range (fun σ : L ≃ₐ[F] L => σ z)).Nonempty := ⟨z, 1, rfl⟩
    dsimp [f]
    rw [dite_eq_left hne]
    obtain ⟨σ, hσ⟩ := hne.some_mem
    rw [← hσ]
    exact minpoly.algEquiv_eq σ z
  refine Set.BijOn.ncard_eq (f := f) ⟨?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl, hcard⟩
    rw [hf_orbit z]
    have hdeg : (minpoly F z).natDegree = n := (horbit_card z).symm.trans hcard
    have htr : Algebra.trace F L z = -((minpoly F z).coeff (n - 1)) := htrace_coeff z hdeg
    refine ⟨minpoly.monic (Algebra.IsIntegral.isIntegral z),
      minpoly.irreducible (Algebra.IsIntegral.isIntegral z), hdeg, ?_⟩
    rw [hz] at htr
    exact neg_eq_zero.mp htr.symm
  · rintro _ ⟨z₁, _, rfl, _⟩ _ ⟨z₂, _, rfl, _⟩ heq
    rw [hf_orbit z₁, hf_orbit z₂] at heq
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := F) (E := L)).mp heq
    change σ z₂ = z₁ at hσ
    ext w
    simp only [Set.mem_range]
    constructor
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ, by rw [AlgEquiv.mul_apply, hσ]⟩
    · rintro ⟨τ, rfl⟩
      exact ⟨τ * σ⁻¹, by rw [AlgEquiv.mul_apply, ← hσ, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]⟩
  · rintro q ⟨hqm, hqi, hqd, hqc⟩
    have hdvd : q ∣ Polynomial.X ^ Nat.card F ^ n - Polynomial.X :=
      hqi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (hqd ▸ dvd_rfl)
    have hsplit_all : ((Polynomial.X ^ Nat.card F ^ n - Polynomial.X : Polynomial F).map
        (algebraMap F L)).Splits :=
      Polynomial.IsSplittingField.splits L (Polynomial.X ^ Nat.card F ^ n - Polynomial.X)
    have hne_all : (Polynomial.X ^ Nat.card F ^ n - Polynomial.X : Polynomial F) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero (one_lt_pow₀ Finite.one_lt_card hn.ne')
    have hsplit_q : (q.map (algebraMap F L)).Splits :=
      hsplit_all.of_dvd (Polynomial.map_ne_zero hne_all) (Polynomial.map_dvd _ hdvd)
    have hroots_pos : 0 < (q.map (algebraMap F L)).roots.card := by
      rw [← hsplit_q.natDegree_eq_card_roots, Polynomial.natDegree_map, hqd]
      exact hn
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp hroots_pos
    have hroot : Polynomial.aeval z q = 0 := by
      have hz' := (Polynomial.mem_roots (Polynomial.map_ne_zero hqm.ne_zero)).mp hz
      simpa [Polynomial.IsRoot.def, Polynomial.eval_map_apply] using hz'
    have hmin : minpoly F z = q :=
      (minpoly.eq_of_irreducible_of_monic hqi hroot hqm).symm
    have hcard : (Set.range (fun σ : L ≃ₐ[F] L => σ z)).ncard = n := by
      rw [horbit_card z, hmin, hqd]
    have hz_tr : Algebra.trace F L z = 0 := by
      rw [htrace_coeff z (hmin ▸ hqd), hmin, hqc, neg_zero]
    exact ⟨Set.range (fun σ : L ≃ₐ[F] L => σ z), ⟨z, hz_tr, rfl, hcard⟩,
      (hf_orbit z).trans hmin⟩

end FiniteField

end

end MetaMathlibExt
