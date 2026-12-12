/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.ZeroOneSquareComposition
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Fourth compositions of zero-one polynomials

We prove Theorem 4 of Banerjee and Kundu, *INTEGERS* 24 (2024), Article A71,
pp. 5–6 (<https://math.colgate.edu/~integers/y71/y71.pdf>). The square-composition
congruence reduces the nontrivial direction to a coefficient comparison modulo four.
-/

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

private theorem expand_two_ne_sq_modFour (f : ℤ[X]) (h01 : IsZeroOnePoly f)
    (hf0 : f.coeff 0 = 1) (hdeg : 0 < f.natDegree) :
    let q := f.map (Int.castRingHom (ZMod 4))
    expand (ZMod 4) 2 q ≠ q ^ 2 := by
  intro q
  have hex : ∃ n : ℕ, 0 < n ∧ f.coeff n ≠ 0 := by
    refine ⟨f.natDegree, hdeg, leadingCoeff_ne_zero.mpr ?_⟩
    intro h
    simp [h] at hdeg
  -- At the first positive index in the support, the square has just two contributions.
  let t := Nat.find hex
  obtain ⟨ht, htne⟩ : 0 < t ∧ f.coeff t ≠ 0 := Nat.find_spec hex
  have hqt : q.coeff t = 1 := by
    simp [q, (h01 t).resolve_left htne]
  have hq0 : q.coeff 0 = 1 := by simp [q, hf0]
  have hqsmall (i : ℕ) (hi : 0 < i) (hit : i < t) : q.coeff i = 0 := by
    have hfi : f.coeff i = 0 := by
      by_contra hne
      exact (Nat.not_le_of_lt hit) (Nat.find_min' hex ⟨hi, hne⟩)
    simp [q, hfi]
  have hleft : (expand (ZMod 4) 2 q).coeff t = 0 := by
    rw [coeff_expand (by decide : 0 < 2)]
    split_ifs with hd
    · exact hqsmall _ (by omega) (by omega)
    · rfl
  have hright : (q ^ 2).coeff t = 2 := by
    rw [pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => q.coeff i * q.coeff j)]
    have hsum :
        (∑ i ∈ ({0, t} : Finset ℕ), q.coeff i * q.coeff (t - i)) =
          ∑ i ∈ Finset.range (t + 1), q.coeff i * q.coeff (t - i) := by
      apply Finset.sum_subset
      · intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl <;> simp
      · intro i hi hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp only [Finset.mem_range] at hi
        rw [hqsmall i (by omega) (by omega), zero_mul]
    rw [← hsum, Finset.sum_pair (Nat.ne_of_gt ht).symm]
    norm_num [hq0, hqt]
  intro he
  have h02 : (0 : ZMod 4) = 2 := hleft.symm.trans ((congrArg (fun p => p.coeff t) he).trans hright)
  exact (by decide : (0 : ZMod 4) ≠ 2) h02

/-- **Reducibility of $f(x^4)$ and $f(x^2)$ for $0,1$-polynomials.** Let
$f \in \mathbb{Z}[x]$ be irreducible in $\mathbb{Z}[x]$ and of positive degree, with every
coefficient equal to $0$ or $1$ and with constant term $f(0) = 1$. Then $f(x^4)$ is not
irreducible in $\mathbb{Z}[x]$ if and only if $f(x^2)$ is not irreducible in $\mathbb{Z}[x]$.

Source: Pradipto Banerjee and Amit Kundu, "On an
Irreducibility Question Concerning Palindromic
Non-cyclotomic 0,1-Polynomials", Theorem 1.4. -/
theorem not_irreducible_comp_four_iff (f : ℤ[X])
    (h01 : IsZeroOnePoly f) (hirr : Irreducible f) (hf0 : f.coeff 0 = 1)
    (hdeg : 0 < f.natDegree) :
    ¬ Irreducible (f.comp (X ^ 4)) ↔ ¬ Irreducible (f.comp (X ^ 2)) := by
  change ¬ Irreducible (expand ℤ 4 f) ↔ ¬ Irreducible (expand ℤ 2 f)
  rw [show (4 : ℕ) = 2 * 2 by decide, expand_mul]
  let g := expand ℤ 2 f
  change ¬ Irreducible (expand ℤ 2 g) ↔ ¬ Irreducible g
  have htwo : 0 < (2 : ℕ) := by decide
  constructor
  · intro hfour hg
    have hg01 : IsZeroOnePoly g := by
      intro i
      change (expand ℤ 2 f).coeff i = 0 ∨ (expand ℤ 2 f).coeff i = 1
      rw [coeff_expand htwo]
      split_ifs
      · exact h01 _
      · exact Or.inl rfl
    have hg0 : g.coeff 0 = 1 := by simp [g, coeff_expand htwo, hf0]
    have hgEven : g.comp (-X) = g := by
      change (f.comp (X ^ 2)).comp (-X) = f.comp (X ^ 2)
      rw [comp_assoc, pow_comp, X_comp, neg_sq]
    have hmod := map_comp_sq_eq_mul g hg01 hg hg0 hfour
    rw [hgEven] at hmod
    change (expand ℤ 2 g).map _ = (g * g).map _ at hmod
    apply expand_two_ne_sq_modFour f h01 hf0 hdeg
    apply expand_injective (R := ZMod 4) htwo
    simpa only [g, map_expand, Polynomial.map_mul, map_mul, pow_two] using hmod
  · intro hg hfour
    let _ := isLocalHom_expand ℤ htwo
    have hnonunit : ¬ IsUnit g := fun hu => hirr.not_isUnit (IsUnit.of_map (expand ℤ 2) f hu)
    obtain ⟨a, b, ha, hb, hab⟩ := (irreducible_or_factor hnonunit).resolve_left hg
    have hfactor : expand ℤ 2 g = expand ℤ 2 a * expand ℤ 2 b := by
      simpa only [map_mul] using congrArg (expand ℤ 2) hab
    rcases hfour.isUnit_or_isUnit hfactor with ha' | hb'
    · exact ha (IsUnit.of_map (expand ℤ 2) a ha')
    · exact hb (IsUnit.of_map (expand ℤ 2) b hb')

end MathlibExt.Algebra.PalindromicZeroOneWanted
