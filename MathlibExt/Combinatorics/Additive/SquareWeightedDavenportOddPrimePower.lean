/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum
public import MathlibExt.Combinatorics.Additive.WeightedDavenport
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The square-weighted Davenport bound for even powers of odd primes

For an odd prime $p$ and a positive even exponent $r$, any sequence of five residues modulo
$p^r$ has a nonempty zero-sum subsequence weighted by nonzero squares. Modulo $p^2$, either
one term vanishes or three terms are each a unit times the same factor (either $1$ or $p$).
For three units, solve a sum of two quadratics modulo $p$ with the first weight fixed at $1$.
Modulo $p^2$, correct the first square root by a multiple of $p$ to cancel the remaining error.
Lift the resulting unit-square-weighted subsequence back to modulus $p^r$.

## References

* Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
  Sequences 27 (2024), Article 24.6.6, pp. 1–16, Lemma 13 (p. 7), Lemma 27 and Theorem 28
  (p. 11). https://cs.uwaterloo.ca/journals/JIS/VOL27/Paul2/paul2.pdf
* Sukumar Das Adhikari, Chantal David and Jorge Jiménez Urroz, *Generalizations of Some Zero-Sum
  Theorems*, INTEGERS 8 (2008), Article A52, pp. 1–11, proof of Theorem 7 (p. 9), credited
  by Paul and Paul for the argument behind Lemma 27.
* For the related root-lifting step at powers of five, see `lift_unit_square_sum_mod_five`
  in `MathlibExt.Combinatorics.Additive.SquareWeightedZeroSumFivePower`. Here the error already
  has square zero, so the correction is performed directly modulo $p^2$.
* The even-power lift is reused from `squareWeightedZeroSum_of_reduction_square` in
  `MathlibExt.Combinatorics.Additive.SquareWeightedZeroSum`.
-/

namespace MetaMathlibExt

open scoped Polynomial

private abbrev reducePrimeSquare (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private theorem exists_squarePair_with_weighted_sum {p : ℕ} [Fact p.Prime] (hpOdd : Odd p)
    (a b c : ZMod p) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∃ u v : ZMod p, a + (u ^ 2 * b + v ^ 2 * c) = 0 := by
  have hbdeg := Polynomial.degree_C_mul_X_pow 2 hb
  have hfdeg : (Polynomial.C b * Polynomial.X ^ 2 - Polynomial.C (-a)).degree = 2 := by
    rw [Polynomial.degree_sub_C (by rw [hbdeg]; decide)]
    simpa only [Nat.cast_ofNat] using hbdeg
  obtain ⟨u, v, huv⟩ := FiniteField.exists_root_sum_quadratic hfdeg
    (Polynomial.degree_C_mul_X_pow 2 hc) (by rw [ZMod.card]; exact Nat.odd_iff.mp hpOdd)
  refine ⟨u, v, ?_⟩
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, sub_neg_eq_add] at huv
  simpa only [add_comm, add_left_comm, add_assoc, mul_comm] using huv

private theorem zero_or_unit_or_prime_mul_unit {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2)) :
    x = 0 ∨ IsUnit x ∨ ∃ u : ZMod (p ^ 2), IsUnit u ∧ x = (p : ZMod (p ^ 2)) * u := by
  obtain ⟨d, hd, u, hu, he⟩ := ZMod.eq_unit_mul_divisor x
  obtain ⟨k, hk, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
  interval_cases k
  · exact Or.inr (Or.inl (by simpa [he] using hu))
  · exact Or.inr (Or.inr ⟨u, hu, by simpa [mul_comm] using he⟩)
  · exact Or.inl (by simp [he])

private theorem unitSquareSubseq_of_three_units {p : ℕ} [hp : Fact p.Prime] (hpOdd : Odd p)
    (x : Fin 3 → ZMod (p ^ 2)) (hx : ∀ i, IsUnit (x i)) :
    HasWeightedZeroSumSubseq (unitSquareSet (p ^ 2)) x := by
  classical
  let ρ := reducePrimeSquare p
  let : IsLocalHom (reducePrimeSquare p) := ZMod.isLocalHom_castHom_pow (by decide)
  have hxρ (i : Fin 3) : ρ (x i) ≠ 0 := ((hx i).map ρ).ne_zero
  obtain ⟨u, v, huv⟩ := exists_squarePair_with_weighted_sum hpOdd
    (ρ (x 0)) (ρ (x 1)) (ρ (x 2)) (hxρ 1) (hxρ 2)
  let b := (u.val : ZMod (p ^ 2)) ^ 2 * x 1 + (v.val : ZMod (p ^ 2)) ^ 2 * x 2
  let err := x 0 + b
  have herr : ρ err = 0 := by
    simpa only [err, b, map_add, map_mul, map_pow, map_natCast, ZMod.natCast_zmod_val] using huv
  -- The error is a multiple of p and has square zero modulo p².
  have herrSq : err ^ 2 = 0 := by
    rcases zero_or_unit_or_prime_mul_unit hp.out err with h | h | ⟨z, _, h⟩
    · simp [h]
    · exact ((h.map ρ).ne_zero herr).elim
    · rw [h, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]
  have htwo : IsUnit (2 : ZMod (p ^ 2)) := by
    have hn : ¬ (2 : ℕ) ∣ p ^ 2 := fun h =>
      (Nat.not_even_iff_odd.mpr hpOdd) (even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow h))
    simpa only [Nat.cast_ofNat] using ZMod.isUnit_prime_of_not_dvd Nat.prime_two hn
  let c := (2 * x 0)⁻¹
  have hc : (2 * x 0) * c = 1 := ZMod.mul_inv_of_unit _ (htwo.mul (hx 0))
  let a := 1 - err * c
  have haρ : ρ a = 1 := by
    change ρ (1 - err * c) = 1
    rw [map_sub, map_one, map_mul, herr, zero_mul, sub_zero]
  have ha : IsUnit a := isUnit_of_map_unit (reducePrimeSquare p) a (haρ.symm ▸ isUnit_one)
  have haSum : a ^ 2 * x 0 + b = 0 := by
    calc
      a ^ 2 * x 0 + b = (x 0 + b) - err * ((2 * x 0) * c) + err ^ 2 * c ^ 2 * x 0 := by
        dsimp only [a]
        ring
      _ = 0 := by simp [hc, herrSq, err]
  have liftWeight (z : ZMod p) :
      (z.val : ZMod (p ^ 2)) ^ 2 = 0 ∨ (z.val : ZMod (p ^ 2)) ^ 2 ∈ unitSquareSet (p ^ 2) := by
    by_cases hz : z = 0
    · simp [hz]
    · refine Or.inr ⟨z.val, isUnit_of_map_unit (reducePrimeSquare p) _ ?_, rfl⟩
      simpa only [map_natCast, ZMod.natCast_zmod_val] using isUnit_iff_ne_zero.mpr hz
  let w : Fin 3 → ZMod (p ^ 2) := ![a ^ 2, (u.val : ZMod (p ^ 2)) ^ 2, (v.val : ZMod (p ^ 2)) ^ 2]
  let J := Finset.univ.filter fun i => w i ≠ 0
  have ha0 : a ^ 2 ≠ 0 := by
    intro h
    have h' := congrArg ρ h
    simp only [map_pow, haρ, one_pow, map_zero, one_ne_zero] at h'
  have hw (i : Fin 3) : w i = 0 ∨ w i ∈ unitSquareSet (p ^ 2) := by
    fin_cases i
    · exact Or.inr ⟨a, ha, rfl⟩
    · exact liftWeight u
    · exact liftWeight v
  refine ⟨J, ⟨0, by simp [J, w, ha0]⟩, w, ?_, ?_⟩
  · intro i hi
    exact (hw i).resolve_left (Finset.mem_filter.mp hi).2
  · rw [Finset.sum_filter]
    calc
      _ = ∑ i : Fin 3, w i * x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases h : w i = 0 <;> simp [h]
      _ = 0 := by
        rw [Fin.sum_univ_three]
        simpa [w, add_assoc, b] using haSum

private theorem unitSquareSubseq_of_five_mod_primeSquare {p k : ℕ} [hp : Fact p.Prime]
    (hpOdd : Odd p) (hk : k = 5) (x : Fin k → ZMod (p ^ 2)) :
    HasWeightedZeroSumSubseq (unitSquareSet (p ^ 2)) x := by
  classical
  by_cases hz : ∃ i, x i = 0
  · obtain ⟨i, hi⟩ := hz
    exact ⟨{i}, Finset.singleton_nonempty _, fun _ => 1, fun _ _ => ⟨1, isUnit_one, by simp⟩,
      by simp [hi]⟩
  have transfer (e : Fin 3 ↪ Fin k) (d : ZMod (p ^ 2)) (u : Fin 3 → ZMod (p ^ 2))
      (hu : ∀ i, IsUnit (u i)) (he : ∀ i, x (e i) = d * u i) :
      HasWeightedZeroSumSubseq (unitSquareSet (p ^ 2)) x := by
    obtain ⟨J, hJ, w, hw, hsum⟩ := unitSquareSubseq_of_three_units hpOdd u hu
    let a := Function.extend e w 0
    refine ⟨J.map e, hJ.map, a, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
      simpa only [a, e.injective.extend_apply] using hw j hj
    · calc
        _ = d * ∑ j ∈ J, w j * u j := by
          rw [Finset.sum_map, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [a]
          rw [e.injective.extend_apply, he, mul_left_comm]
        _ = 0 := by rw [hsum, mul_zero]
  let U := Finset.univ.filter fun i : Fin k => IsUnit (x i)
  let N := Finset.univ.filter fun i : Fin k => ¬ IsUnit (x i)
  have hcard : U.card + N.card = 5 := by
    simpa only [Finset.card_univ, Fintype.card_fin, hk] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => IsUnit (x i))
  have pick (J : Finset (Fin k)) (hJ : 3 ≤ J.card) : ∃ e : Fin 3 ↪ Fin k, ∀ i, e i ∈ J := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (β := J)
      (by simpa only [Fintype.card_fin, Fintype.card_coe] using hJ)
    exact ⟨e.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => (e i).property⟩
  rcases (by omega : 3 ≤ U.card ∨ 3 ≤ N.card) with hU | hN
  · obtain ⟨e, he⟩ := pick U hU
    exact transfer e 1 (fun i => x (e i)) (fun i => (Finset.mem_filter.mp (he i)).2)
      (fun _ => (one_mul _).symm)
  · obtain ⟨e, he⟩ := pick N hN
    have hfactor (i : Fin 3) : ∃ u : ZMod (p ^ 2), IsUnit u ∧ x (e i) = (p : ZMod (p ^ 2)) * u := by
      exact ((zero_or_unit_or_prime_mul_unit hp.out (x (e i))).resolve_left
        (fun h => hz ⟨e i, h⟩)).resolve_left (Finset.mem_filter.mp (he i)).2
    choose u hu h using hfactor
    exact transfer e p u hu h

@[expose] public section

/-- **Representatives of a set of residues.** Let $n$ be a natural number and $A$ a subset of
$\mathbb{Z}_n$. The representatives of $A$ form the finite set of natural numbers $a$ with
$0 \le a < n$ whose residue modulo $n$ lies in $A$.

A natural number $a$ acts on $\mathbb{Z}_n$ by $x \mapsto a x$. For $n \ge 1$ every residue has
exactly one representative below $n$, so the weighted Davenport constant of $\mathbb{Z}_n$ with
the representatives of $A$ as weights is the paper's $D_A$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public noncomputable def zmodWeightReps {n : ℕ} (A : Set (ZMod n)) : Finset ℕ :=
  open Classical in (Finset.range n).filter fun a => (a : ZMod n) ∈ A

/-- **Membership in the weight representatives.** Let $A \subseteq \mathbb{Z}/n\mathbb{Z}$.
A natural number $a$ lies in the set of weight representatives of $A$ if and only if $a < n$ and
the residue of $a$ modulo $n$ lies in $A$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Introduction. -/
public theorem mem_zmodWeightReps {n : ℕ} {A : Set (ZMod n)} {a : ℕ} :
    a ∈ zmodWeightReps A ↔ a < n ∧ (a : ZMod n) ∈ A := by
  classical
  simp [zmodWeightReps]

end

/-- **The square-weighted Davenport constant of an even power of an odd prime is at most five.**
Let $p$ be an odd prime, let $r$ be a nonzero even natural number, let $S(p^r)$ be the set of
nonzero squares in $\mathbb{Z}_{p^r}$, and let $A$ be the set of integers $a$ with $0 \le a < p^r$
whose residue modulo $p^r$ lies in $S(p^r)$. Then the $A$-weighted Davenport constant
$D_{S(p^r)}$ of $\mathbb{Z}_{p^r}$ is at most $5$.

Source: Krishnendu Paul and Shameek Paul, *Square-Weighted Zero-Sum Constants*, Journal of Integer
Sequences 27 (2024), Article 24.6.6, Theorem 28. -/
public theorem weightedDavenport_squareSet_oddPrimePower_le_five (p r : ℕ)
    (hp : p.Prime) (hpOdd : Odd p) (hr0 : r ≠ 0) (hrEven : Even r) :
    weightedDavenport (zmodWeightReps (squareSet (p ^ r))) (ZMod (p ^ r)) ≤ 5 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.ne_zero⟩
  apply weightedDavenport_le (ℓ := 5)
  intro s hs hfree
  let x (i : Fin s.length) : ZMod (p ^ 2) := ZMod.cast (s.get i)
  obtain ⟨J, hJ, a, ha, hsum⟩ := unitSquareSubseq_of_five_mod_primeSquare hpOdd hs x
  let e := J.equivFin.symm
  let T (i : Fin J.card) := s.get (e i).val
  have hT : HasWeightedZeroSum (unitSquareSet (p ^ 2))
      (fun i => (ZMod.cast (T i) : ZMod (p ^ 2))) := by
    refine ⟨fun i => a (e i).val, fun i => ha _ (e i).property, ?_⟩
    calc
      _ = ∑ i : J, a i.val * x i.val := e.sum_comp (fun i : J => a i.val * x i.val)
      _ = 0 := (Finset.sum_attach J fun i => a i * x i).trans hsum
  obtain ⟨w, hw, hwSum⟩ := squareWeightedZeroSum_of_reduction_square p r J.card
    hp.two_le hr0 hrEven T hT
  let b (i : Fin s.length) : ℕ := if hi : i ∈ J then (w (e.symm ⟨i, hi⟩)).val else 0
  refine hfree J hJ b (fun i hi => ?_) ?_
  · exact mem_zmodWeightReps.mpr ⟨by simpa [b, hi] using (w (e.symm ⟨i, hi⟩)).val_lt,
      by simpa [b, hi] using hw (e.symm ⟨i, hi⟩)⟩
  · rw [← Finset.sum_attach]
    change (∑ i : J, b i.val • s.get i.val) = 0
    rw [← e.sum_comp (fun i : J => b i.val • s.get i.val)]
    simpa [b, T, nsmul_eq_mul] using hwSum

end MetaMathlibExt
