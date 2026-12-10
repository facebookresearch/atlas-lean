/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Data.ZMod.QuotientRing
import MathlibExt.NumberTheory.EvenIntersectionSubset
import MathlibExt.NumberTheory.UnitWeightedZeroSumPrimePowerParity


/-!
# Unit-weighted zero sums of even length

An even subset satisfying the prime-power divisibility conditions gives unit weights in each
prime-power coordinate. The Chinese remainder equivalence combines those weights modulo `n`.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38 (arXiv:2203.02665).
-/

open scoped ArithmeticFunction.Omega

namespace MetaMathlibExt

open scoped Classical in
private theorem exists_even_filters {a m : ℕ} (hme : Even m) (hm : 2 ^ a ≤ m)
    (P : Fin a → Fin (m + a) → Prop) :
    ∃ I : Finset (Fin (m + a)), I.card = m ∧ ∀ t, Even (I.filter (P t)).card := by
  classical
  let f (j : Fin (m + a)) : ℕ := j.val + 1
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    dsimp [f] at h
    omega
  let X (t : Fin a) := (Finset.univ.filter (P t)).image f
  obtain ⟨Y, hY, hcard, heven⟩ := exists_card_even_inter hme hm X
  let I := Finset.univ.filter fun j => f j ∈ Y
  have hsurj (j : ℕ) (hj : j ∈ Y) : ∃ i : Fin (m + a), f i = j := by
    have hbounds := Finset.mem_Icc.mp (hY hj)
    exact ⟨⟨j - 1, by omega⟩, by dsimp [f]; omega⟩
  have hI : I.card = Y.card := by
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      exact (Finset.mem_filter.mp hj).2
    · intro i hi j hj hij
      exact hf hij
    · intro j hj
      obtain ⟨i, rfl⟩ := hsurj j hj
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  refine ⟨I, hI.trans hcard, fun t => ?_⟩
  have hfilter : (I.filter (P t)).card = (Y ∩ X t).card := by
    apply Finset.card_bij (fun j _ => f j)
    · intro j hj
      obtain ⟨hjI, hjP⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hjI).2,
        Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjP⟩, rfl⟩⟩
    · intro i hi j hj hij
      exact hf hij
    · intro j hj
      obtain ⟨hjY, hjX⟩ := Finset.mem_inter.mp hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hjX
      exact ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjY⟩, (Finset.mem_filter.mp hi).2⟩, rfl⟩
  exact hfilter ▸ heven t

set_option quotPrecheck false in
local notation "HasUnitWeightedZeroSumOfCard" n:max L:max x:max =>
  ∃ I : Finset _, I.card = L ∧
    ∃ a : _ → ZMod n, (∀ i ∈ I, IsUnit (a i)) ∧ ∑ i ∈ I, a i * x i = 0

/-- **Unit-weighted zero sums of even length in $\mathbb{Z}_n$.** Let $n \ge 1$, let $\Omega(n)$ be
the number of prime factors of $n$ counted with multiplicity, and let $m$ be even with
$2^{\Omega(n)} \le m$. Then every sequence $x_1, \dots, x_{m + \Omega(n)}$ in
$\mathbb{Z}_n = \mathbb{Z}/n\mathbb{Z}$ has a unit-weighted zero-sum subsequence of length $m$:
there are a set $I \subseteq \{1, \dots, m + \Omega(n)\}$ with $|I| = m$ and units $a_i$ of
$\mathbb{Z}_n$ for $i \in I$ such that $\sum_{i \in I} a_i x_i = 0$.

Source: Santanu Mondal, Krishnendu Paul and Shameek Paul, *On Unit-Weighted Zero-Sum Constants
of `ℤ_n`*, INTEGERS 24 (2024), Article A38, Theorem 5.5 (`integers-2024-A38-thm-5-5`). -/
public theorem exists_unitWeightedZeroSum_card {n m : ℕ} (hn : 0 < n) (hme : Even m)
    (hm : 2 ^ Ω n ≤ m) (x : Fin (m + Ω n) → ZMod n) :
    HasUnitWeightedZeroSumOfCard n m x := by
  classical
  let E := ZMod.equivPi n (Nat.ne_of_gt hn)
  let T := Σ p : n.primeFactors, Fin (n.factorization p)
  have hT : Fintype.card T = Ω n := by
    simp only [T, Fintype.card_sigma, Fintype.card_fin]
    rw [ArithmeticFunction.cardFactors_eq_sum_factorization]
    simp [Finsupp.sum, Nat.support_factorization, Finset.sum_attach]
  let eT : T ≃ Fin (Ω n) := Fintype.equivFinOfCardEq hT
  let P (t : Fin (Ω n)) (j : Fin (m + Ω n)) : Prop :=
    ¬ (eT.symm t).1.val ^ ((eT.symm t).2.val + 1) ∣ (E (x j) (eT.symm t).1).val
  obtain ⟨I, hI, hparity⟩ := exists_even_filters hme hm P
  let e : Fin m ≃ I := (Fintype.equivFinOfCardEq (by simpa using hI)).symm
  have hcoordinate (p : n.primeFactors) :
      ∃ b : Fin m → ZMod (p.val ^ n.factorization p.val),
        (∀ j, IsUnit (b j)) ∧ ∑ j, b j * E (x (e j).val) p = 0 := by
    apply unitWeightedZeroSum_of_even_nonDivisible (Nat.mem_primeFactors.mp p.property).1
    intro k hk
    have hk' := Finset.mem_Icc.mp hk
    let t : T := ⟨p, ⟨k - 1, by omega⟩⟩
    have hPt (j : Fin (m + Ω n)) : P (eT t) j ↔ ¬ p.val ^ k ∣ (E (x j) p).val := by
      dsimp only [P]
      rw [eT.symm_apply_apply]
      change (¬ p.val ^ (k - 1 + 1) ∣ (E (x j) p).val) ↔ _
      rw [Nat.sub_add_cancel hk'.1]
    have hcard :
        (Finset.univ.filter fun j : Fin m => ¬ p.val ^ k ∣ (E (x (e j).val) p).val).card =
          (I.filter (P (eT t))).card := by
      apply Finset.card_bij (fun j _ => (e j).val)
      · intro j hj
        exact Finset.mem_filter.mpr ⟨(e j).property,
          (hPt _).mpr (Finset.mem_filter.mp hj).2⟩
      · intro i hi j hj hij
        exact e.injective (Subtype.ext hij)
      · intro j hj
        obtain ⟨hjI, hjP⟩ := Finset.mem_filter.mp hj
        refine ⟨e.symm ⟨j, hjI⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa using (hPt j).mp hjP
        · simp
    rw [hcard]
    convert hparity (eT t) using 1
    congr 1
    exact (Finset.filter_congr_decidable I (P (eT t))
      (fun j => Classical.propDecidable (P (eT t) j))).symm
  choose b hb hsum using hcoordinate
  let c (j : Fin m) : ZMod n := E.symm (fun p => b p j)
  have hc (j : Fin m) : IsUnit (c j) :=
    (Pi.isUnit_iff.mpr (fun p => hb p j)).map E.symm
  have hzero : ∑ j, c j * x (e j).val = 0 := by
    apply E.injective
    ext p
    simpa [map_sum, map_mul, c, Finset.sum_apply] using hsum p
  let a (j : Fin (m + Ω n)) : ZMod n :=
    if hj : j ∈ I then c (e.symm ⟨j, hj⟩) else 1
  refine ⟨I, hI, a, ?_, ?_⟩
  · intro j hj
    simp only [a, dite_eq_left hj]
    exact hc _
  · rw [← Finset.sum_coe_sort]
    calc
      ∑ j : I, a j.val * x j.val = ∑ j : Fin m, c j * x (e j).val := by
        apply Fintype.sum_equiv e.symm
        intro j
        simp [a, j.property]
      _ = 0 := hzero

end MetaMathlibExt
