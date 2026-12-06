/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Polynomial.KasselReutenauerLaurentCoefficients
import MathlibExt.Algebra.Polynomial.ChebyshevCPositivity

/-!
# Positivity of the Kassel–Reutenauer polynomials

For $n \ge 1$ and integers $N \ge 2$, the polynomial $\bar P_n$ satisfies $\bar P_n(N)>0$.
Its expansion in monic Chebyshev polynomials has nonnegative weights. For $n \ge 2$, the
term indexed by $n-1$ has weight one and is positive; for $n=1$ the constant term is one.

## References

* Christian Kassel and Christophe Reutenauer, *Pairs of Intertwined Integer Sequences*,
  Journal of Integer Sequences 29 (2026), Article 26.4.4, pp. 1–25, Proposition 1 (p. 6),
  equation (9), Proposition 6 (p. 10), and Lemma 14 (p. 13).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kassel/kas20.pdf
-/

open Polynomial

namespace MetaMathlibExt

/-- **Positivity of the Kassel–Reutenauer polynomials at integers $N \ge 2$.** For every $n \ge 1$
and every integer $N \ge 2$, the Kassel–Reutenauer polynomial $\bar P_n$ satisfies
$\bar P_n(N) > 0$.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 1 (p. 6)
(`jis-2026-26.4.4-prop-1`). -/
public theorem kasselReutenauerPoly_eval_pos (n : ℕ) (hn : 1 ≤ n) (N : ℤ) (hN : 2 ≤ N) :
    0 < (kasselReutenauerPoly n).eval N := by
  have hC (i : ℕ) : 0 < (Chebyshev.C ℤ i).eval N := by
    have h := chebyshevC_eval_pos_of_two_le i (N : ℝ) (by exact_mod_cast hN)
    change 0 < (Chebyshev.C ℝ i).eval ((Int.castRingHom ℝ) N) at h
    rw [← Chebyshev.map_C (Int.castRingHom ℝ), eval_map_apply] at h
    change (0 : ℝ) < Int.cast ((Chebyshev.C ℤ i).eval N) at h
    exact_mod_cast h
  simp only [kasselReutenauerPoly, eval_add, eval_natCast, eval_finsetSum, eval_natCast_mul]
  by_cases h : n = 1
  · subst n
    have ha := kasselReutenauerCoeff_eq_one 1 0 (by decide) (by decide) (by decide)
    simp [ha]
  · have hnonneg (i : ℕ) : 0 ≤ (kasselReutenauerCoeff n i : ℤ) * (Chebyshev.C ℤ i).eval N :=
      mul_nonneg (Int.natCast_nonneg _) (hC i).le
    have hmem : n - 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have ha := kasselReutenauerCoeff_eq_one n (n - 1) hn (by omega) le_rfl
    have hsum : 0 < ∑ i ∈ Finset.Icc 1 (n - 1),
        (kasselReutenauerCoeff n i : ℤ) * (Chebyshev.C ℤ i).eval N := by
      refine Finset.sum_pos' (fun i _ => hnonneg i) ⟨n - 1, hmem, ?_⟩
      simpa only [ha, Nat.cast_one, one_mul] using hC (n - 1)
    exact add_pos_of_nonneg_of_pos (Int.natCast_nonneg _) hsum

end MetaMathlibExt
