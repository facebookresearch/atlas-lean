/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import MathlibExt.NumberTheory.ValuationOnePoints

/-!
# Univariate polynomial roots modulo a prime square

For a nonzero integer polynomial with nonzero discriminant, the number of roots in
`{0, …, p² - 1}` modulo `p²` is at most its degree for every sufficiently large prime `p`.
For a nonzero constant polynomial there are no such roots once `p` exceeds its absolute value.

## References

* Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a Polynomial
  in Two Variables*, INTEGERS 26 (2026), Article A82, p. 8, Proposition 1 and Corollary 1.
  https://zenodo.org/records/20931279/files/aa82.pdf
* `MathlibExt.NumberTheory.ValuationOnePoints` supplies the one-lift bound
  `MetaMathlibExt.card_lift_padicVal_gt_one_le_one` (Proposition 1).
-/

namespace MetaMathlibExt

open Polynomial

/-- **Few residues modulo $p^2$ with valuation above one.** Let $g \in \mathbb{Z}[x]$ be a
non-zero polynomial of degree $d$ with non-zero discriminant. Then there is a natural number $P$
such that for every prime $p \ge P$, at most $d$ integers $x$ with $0 \le x < p^2$ satisfy
$p^2 \mid g(x)$.

Source: Krishnan Rajkumar and Shubham, *On the Distribution of Points of Valuation 1 for a
Polynomial in Two Variables*, INTEGERS 26 (2026), Article A82, Corollary 1
(`integers-2026-A82-cor-1`). -/
public theorem card_padicVal_gt_one_le_natDegree (g : Polynomial ℤ) (hg : g ≠ 0)
    (hdisc : g.discr ≠ 0) :
    ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
      ((Finset.range (p ^ 2)).filter fun x : ℕ =>
        (p : ℤ) ^ 2 ∣ g.eval (x : ℤ)).card ≤ g.natDegree := by
  by_cases hd : g.natDegree = 0
  · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hd
    refine ⟨a.natAbs + 1, fun p _ hp => ?_⟩
    rw [Finset.filter_false_of_mem]
    · simp
    · intro x _ hx
      have hdiv : (p : ℤ) ∣ a := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (by simpa using hx)
      have ha : a ≠ 0 := by simpa using hg
      have hle := Int.natAbs_le_of_dvd_ne_zero hdiv ha
      simp at hle
      omega
  let R := g.resultant g.derivative
  have hR : R ≠ 0 := by
    dsimp only [R]
    have hd' := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    rw [natDegree_derivative, resultant_deriv hd']
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by decide)) (leadingCoeff_ne_zero.mpr hg)) hdisc
  let a := g.leadingCoeff * R
  have ha : a ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hg) hR
  refine ⟨max g.natDegree a.natAbs + 1, fun p hp hP => ?_⟩
  let : Fact p.Prime := ⟨hp⟩
  let ρ : ℤ →+* ZMod p := Int.castRingHom _
  have hap : a.natAbs < p := (le_max_right _ _).trans_lt (Nat.lt_of_succ_le hP)
  have hdp : g.natDegree < p := (le_max_left _ _).trans_lt (Nat.lt_of_succ_le hP)
  have haρ : ρ a ≠ 0 := by
    intro h
    have hle := Int.natAbs_le_of_dvd_ne_zero ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h) ha
    exact hap.not_ge (by simpa using hle)
  have hprod : ρ g.leadingCoeff * ρ R ≠ 0 := by simpa only [← map_mul] using haρ
  have hlead : ρ g.leadingCoeff ≠ 0 := (mul_ne_zero_iff.mp hprod).1
  have hlead' : ρ g.derivative.leadingCoeff ≠ 0 := by
    rw [leadingCoeff_derivative, map_mul, map_natCast]
    exact mul_ne_zero hlead fun h => hdp.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let f := g.map ρ
  have hfdeg : f.natDegree = g.natDegree := natDegree_map_of_leadingCoeff_ne_zero ρ hlead
  have hf : f ≠ 0 := by
    intro h
    exact hd (by simpa [h] using hfdeg.symm)
  have hres : f.resultant (g.derivative.map ρ) ≠ 0 := by
    dsimp only [f]
    rw [natDegree_map_of_leadingCoeff_ne_zero ρ hlead,
      natDegree_map_of_leadingCoeff_ne_zero ρ hlead', resultant_map_map]
    exact (mul_ne_zero_iff.mp hprod).2
  have hcop : IsCoprime f (g.derivative.map ρ) := by
    by_contra h
    exact hres (resultant_eq_zero_iff.mpr ⟨Or.inl hf, h⟩)
  have eval_cast (q : Polynomial ℤ) (x : ℕ) :
      (q.map ρ).eval (x : ZMod p) = 0 ↔ (p : ℤ) ∣ q.eval (x : ℤ) := by
    have he := q.eval_map_apply ρ (x : ℤ)
    rw [show ρ (x : ℤ) = (x : ZMod p) by simp [ρ]] at he
    rw [he]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd _ _
  have hsimple (r : ℕ) : ¬ ((p : ℤ) ∣ g.eval (r : ℤ) ∧ (p : ℤ) ∣ g.derivative.eval (r : ℤ)) := by
    rintro ⟨h, h'⟩
    have hcop' := hcop.map (evalRingHom (r : ZMod p))
    change IsCoprime ((g.map ρ).eval (r : ZMod p)) ((g.derivative.map ρ).eval (r : ZMod p)) at hcop'
    rw [(eval_cast g r).mpr h, (eval_cast g.derivative r).mpr h'] at hcop'
    simp at hcop'
  let s := (Finset.range (p ^ 2)).filter fun x : ℕ => (p : ℤ) ^ 2 ∣ g.eval (x : ℤ)
  calc
    s.card ≤ f.roots.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => (x : ZMod p))
      · intro x hx
        have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
        exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr
          ((eval_cast g x).mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hx')))
      · intro x hx y hy hxy
        have hr := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
        have lift_mem (z : ℕ) (hz : z ∈ s) (hzr : z % p = x % p) :
            z / p ∈ (Finset.range p).filter
              fun k : ℕ => (p : ℤ) ^ 2 ∣ g.eval (((x % p : ℕ) : ℤ) + k * p) := by
          obtain ⟨hzlt, hzdiv⟩ := Finset.mem_filter.mp hz
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · exact (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_two] using hzlt)
          · have hzdecomp : x % p + z / p * p = z := by
              rw [← hzr, mul_comm]
              exact Nat.mod_add_div z p
            simpa only [Int.natCast_add, Int.natCast_mul] using
              (show (p : ℤ) ^ 2 ∣ g.eval (↑(x % p + z / p * p) : ℤ) from hzdecomp.symm ▸ hzdiv)
        have hquot := Finset.card_le_one.mp
          (card_lift_padicVal_gt_one_le_one hp g (Nat.mod_lt x hp.pos) (hsimple (x % p)))
          _ (lift_mem x (Finset.mem_coe.mp hx) rfl) _ (lift_mem y (Finset.mem_coe.mp hy) hr.symm)
        simpa only [Nat.mod_add_div] using congrArg₂ (fun r k => r + p * k) hr hquot
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := hfdeg ▸ card_roots' f

end MetaMathlibExt
