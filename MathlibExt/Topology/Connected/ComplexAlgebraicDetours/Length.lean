/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Connected.ComplexAlgebraicDetours.Common
public import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Tactic

/-!
# The length of a detour, including the case of equal endpoints
-/

public noncomputable section
open Set AffineMap Metric
namespace Topology.ComplexAlgebraicDetours

/-- **The sum of the two detour lengths is an explicit multiple of the endpoint distance.**
In a complex normed space, the real segments from $x$ to $x+(1/2+it)(y-x)$ and then to $y$
have total length $\sqrt{1+4t^2}\,d(x,y)$. No avoidance assumption or division by the distance
between the endpoints is needed.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem length_factor {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (x y : E) (t : ℝ) : dist x (bend x y t) + dist (bend x y t) y =
      Real.sqrt (1 + 4 * t ^ 2) * dist x y := by
  have a : ‖1 - peak t‖ = ‖peak t‖ := by
    rw [Complex.norm_def, Complex.norm_def]; congr 1
    simp [Complex.normSq_apply, peak]; ring
  rw [bend, dist_left_lineMap, dist_lineMap_right, a, ← add_mul]; congr 1
  have fact : (‖peak t‖ + ‖peak t‖) ^ 2 = 1 + 4 * t ^ 2 := by
    have h := Complex.sq_norm (peak t)
    change ‖peak t‖ ^ 2 = (1 / 2 : ℝ) * (1 / 2) + t * t at h
    nlinarith
  rw [← fact, Real.sqrt_sq (by positivity)]

/-- **A common detour height makes all relative excess lengths arbitrarily small.**
For a countable list of pairs of surviving points in complex $n$-space outside countably many
algebraic sets, and each $\varepsilon>0$, one real height gives two-segment paths for all pairs
in the complement, of lengths at most $(1+\varepsilon)$ times the respective endpoint distances.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §14, Problem 14.26x, printed p. 80.
-/
theorem simultaneous_short {n : ℕ} {ι κ : Type*} [Countable ι] [Countable κ]
    (I : ι → Ideal (MvPolynomial (Fin n) ℂ)) (x y : κ → Fin n → ℂ)
    (hx : ∀ j i, x j ∉ MvPolynomial.zeroLocus ℂ (I i))
    (hy : ∀ j i, y j ∉ MvPolynomial.zeroLocus ℂ (I i)) {ε : ℝ} (pos : 0 < ε) :
    ∃ t : ℝ, ∀ j, range (detour (x j) (y j) t) ⊆ (⋃ i, MvPolynomial.zeroLocus ℂ (I i))ᶜ ∧
      dist (x j) (bend (x j) (y j) t) + dist (bend (x j) (y j) t) (y j) ≤
        (1 + ε) * dist (x j) (y j) := by
  let U := {t : ℝ | Real.sqrt (1 + 4 * t ^ 2) < 1 + ε}
  have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have ne : U.Nonempty := ⟨0, by simpa [U] using pos⟩
  obtain ⟨t, ht, safe⟩ := choose_height I x y hx hy op ne
  exact ⟨t, fun j => ⟨safe j, (length_factor ..).trans_le (mul_le_mul_of_nonneg_right
    (show Real.sqrt (1 + 4 * t ^ 2) < 1 + ε from ht).le dist_nonneg)⟩⟩

end Topology.ComplexAlgebraicDetours
