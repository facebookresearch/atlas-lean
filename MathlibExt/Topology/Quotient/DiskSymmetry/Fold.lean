/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.DiskSymmetry.Angular
import Mathlib.Tactic

/-!
# Folding angular power coordinates across the real diameter
-/

public noncomputable section
open Set Metric NormedSpace Complex
open scoped ComplexConjugate
namespace Topology.DiskSymmetry

@[expose]
def fold (z : ℂ) : ℂ := ⟨z.re, |z.im|⟩

lemma fold_norm (z : ℂ) : ‖fold z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [Complex.sq_norm, Complex.normSq_apply, fold, ← sq]

lemma fold_continuous : Continuous fold :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk Complex.continuous_im.abs)

lemma fold_fixed {z : ℂ} (hz : 0 ≤ z.im) : fold z = z := Complex.ext rfl (abs_of_nonneg hz)

lemma fold_eq (z w : ℂ) : fold z = fold w ↔ w = z ∨ w = conj z := by
  constructor
  · intro h; have a := congrArg Complex.re h; have b := congrArg Complex.im h
    change z.re = w.re at a; change |z.im| = |w.im| at b
    rcases abs_eq_abs.mp b with e | e
    · exact Or.inl (Complex.ext a.symm e.symm)
    · exact Or.inr (Complex.ext a.symm (by simpa using (neg_eq_iff_eq_neg.mpr e).symm))
  · rintro (rfl | rfl); · rfl
    apply Complex.ext <;> simp [fold]

lemma angular_conj (n : ℕ) (z : ℂ) : angular n (conj z) = conj (angular n z) := by
  simp [angular, NormedSpace.normalize, Complex.real_smul]

/-- **Two generator types describe all fibers of the folded angular power.**
For $n\ge1$ and a primitive $n$th root $\zeta$, first multiply the argument by $n$ without
changing the radius, then reflect negative imaginary parts to positive ones. The points with
the same image as $z$ are exactly $\zeta^jz$ and $\zeta^j\overline z$ for $0\le j<n$.

Source: Derived here for the disk symmetries posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§22, Problem 22.9(1–3), printed p. 121. -/
theorem folded_fiber {n : ℕ} (hn : n ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (z w : ℂ) :
    fold (angular n z) = fold (angular n w) ↔
      (∃ j < n, w = ζ ^ j * z) ∨ (∃ j < n, w = ζ ^ j * conj z) := by
  rw [fold_eq, ← angular_conj]; exact or_congr ((eq_comm).trans (angular_fiber hn hζ z w))
    (eq_comm.trans (angular_fiber hn hζ (conj z) w))

end Topology.DiskSymmetry
