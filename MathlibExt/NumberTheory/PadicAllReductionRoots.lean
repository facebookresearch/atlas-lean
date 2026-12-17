/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic

/-!
# Detecting a root over the p-adic integers by all finite reductions

## References

* A. Sutherland, *18.782 Introduction to Arithmetic Geometry*, Fall 2013, Lecture 8, Theorem 8.4.
-/

namespace PadicInt
open Polynomial

/-- **A p-adic polynomial has a root exactly when every finite reduction has one.**
Let $p$ be a prime and $f$ a polynomial with coefficients in the $p$-adic integers. Then $f$
has a root in that ring if and only if for every $n\ge1$ its coefficientwise reduction
modulo $p^n$ has a root in $\mathbb Z/p^n\mathbb Z$. The finite roots need not be supplied
compatibly, and no condition on the derivative is required.

Source: A. Sutherland, [*18.782 Introduction to Arithmetic Geometry*, Lecture 8](https://math.mit.edu/classes/18.782/2013fa/LectureNotes8.pdf), Fall 2013, Theorem 8.4, p. 2. -/
public theorem padic_polynomial_root_iff_all_reductions {p : ℕ} [Fact p.Prime]
    (f : Polynomial ℤ_[p]) : (∃ x : ℤ_[p], f.IsRoot x) ↔
      ∀ n : ℕ, 1 ≤ n → ∃ r : ZMod (p^n), (f.map (toZModPow n)).IsRoot r := by
  constructor
  · rintro ⟨x,hx⟩ n _; exact ⟨toZModPow n x,by simp [IsRoot.def,eval_map_apply,hx.eq_zero]⟩
  · intro H
    let T (n : ℕ) := {x : ℤ_[p] | toZModPow n (f.eval x) = 0}
    have memT (n : ℕ) (x : ℤ_[p]) : x ∈ T n ↔ f.eval x ∈ Ideal.span {(p : ℤ_[p])^n} := by
      change f.eval x ∈ RingHom.ker (toZModPow n) ↔ _; rw [ker_toZModPow]
    have closed (n : ℕ) : IsClosed (T n) := by
      have e : T n = {x : ℤ_[p] | ‖f.eval x‖ ≤ (p : ℝ)^(-(n : ℤ))} := by
        ext x; rw [memT,←norm_le_pow_iff_mem_span_pow]; rfl
      rw [e]; exact isClosed_le (continuous_norm.comp f.continuous) continuous_const
    have dec (n : ℕ) : T (n+1) ⊆ T n := by
      intro x h; rw [memT] at h ⊢
      exact Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow _ (by omega)) h
    have nonempty (n : ℕ) : (T n).Nonempty := by
      cases n with
      | zero => exact ⟨0, (memT _ _).mpr (by simp)⟩
      | succ n =>
        obtain ⟨r,hr⟩ := H (n+1) (by omega)
        refine ⟨(r.val : ℤ_[p]),?_⟩
        change toZModPow (n+1) (f.eval _) = 0
        rw [← eval_map_apply, map_natCast, ZMod.natCast_zmod_val]; exact hr
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T dec
      nonempty (closed 0).isCompact closed
    refine ⟨x,ext_of_toZModPow.mp ?_⟩
    intro n; rw [map_zero]; exact Set.mem_iInter.mp hx n

end PadicInt
