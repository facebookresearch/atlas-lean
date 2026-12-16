/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A least envelope with prescribed template contacts

The translate of `g i` through `(x i, f (x i))` must lie below `f` everywhere. Starting
from a lower bound at a site, move along one template to the next site, switch templates,
and repeat. Each such path forces a lower bound at any final query point. The supremum
of these bounds still satisfies every contact because a path can be extended by one site.
-/

public section

namespace MathlibExt.Analysis.Convex

open Finset
open scoped NNReal

variable {I E : Type*}

/-- Suppose `f` meets lower bounds `L` at sites `x`, and each template `g i` translated
to touch `f` at `x i` lies below `f`. The initial lower bound plus the template increments
along any finite path of sites and a final step to `y` is at most `f y`. This needs no
regularity assumptions on the functions or structure on the sites' ambient type. -/
theorem template_contact_path_le (x : I → E) (g : I → E → ℝ) (L : I → ℝ) (f : E → ℝ)
    (hl : ∀ i, L i ≤ f (x i)) (hc : ∀ i y, f (x i) + (g i y - g i (x i)) ≤ f y)
    (p : ℕ → I) (n : ℕ) (y : E) :
    L (p 0) + (∑ k ∈ range n, (g (p k) (x (p (k + 1))) - g (p k) (x (p k)))) +
      (g (p n) y - g (p n) (x (p n))) ≤ f y := by
  have hsum : (∑ k ∈ range n, (g (p k) (x (p (k + 1))) - g (p k) (x (p k)))) ≤
      f (x (p n)) - f (x (p 0)) := by
    rw [← sum_range_sub (fun k => f (x (p k))) n]
    exact sum_le_sum fun k _ => by linarith only [hc (p k) (x (p (k + 1)))]
  linarith only [hsum, hl (p 0), hc (p n) y]

/-- For a nonempty family of convex `K`-Lipschitz templates on a pseudometric real module,
there is a convex `K`-Lipschitz function below a ceiling `U` meeting the lower bounds `L`
at sites `x`, with each translated template touching from below at its site, and least
among all functions satisfying the lower bounds and contacts, if and only if every finite
template path from a lower bound to any point `y` gives a value at most `U y`.
The competitors need not be convex, Lipschitz or below the ceiling. -/
theorem exists_least_template_contact_iff [Nonempty I] [AddCommMonoid E] [Module ℝ E]
    [PseudoMetricSpace E] (x : I → E) (g : I → E → ℝ) (L : I → ℝ) (U : E → ℝ) (K : ℝ≥0)
    (hg : ∀ i, ConvexOn ℝ Set.univ (g i)) (hk : ∀ i, LipschitzWith K (g i)) :
    (∃ f : E → ℝ, ConvexOn ℝ Set.univ f ∧ LipschitzWith K f ∧ f ≤ U ∧
      IsLeast {h : E → ℝ | (∀ i, L i ≤ h (x i)) ∧
        ∀ i y, h (x i) + (g i y - g i (x i)) ≤ h y} f) ↔
    ∀ (p : ℕ → I) (n : ℕ) (y : E),
      L (p 0) + (∑ k ∈ range n, (g (p k) (x (p (k + 1))) - g (p k) (x (p k)))) +
        (g (p n) y - g (p n) (x (p n))) ≤ U y := by
  constructor
  · rintro ⟨f, _, _, hu, hf⟩ p n y
    exact (template_contact_path_le x g L f hf.1.1 hf.1.2 p n y).trans (hu y)
  · intro h
    let gain (i : I) (y : E) := g i y - g i (x i)
    let path (p : ℕ → I) (n : ℕ) := L (p 0) + ∑ k ∈ range n, gain (p k) (x (p (k + 1)))
    let values (y : E) := {r : ℝ | ∃ (p : ℕ → I) (n : ℕ), r = path p n + gain (p n) y}
    let f (y : E) := sSup (values y)
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have ne (y : E) : (values y).Nonempty := ⟨_, fun _ => i₀, 0, rfl⟩
    have upper (y : E) : ∀ a ∈ values y, a ≤ U y := by
      rintro _ ⟨p, n, rfl⟩
      exact h p n y
    have below (p : ℕ → I) (n : ℕ) (y : E) : path p n + gain (p n) y ≤ f y :=
      le_csSup (s := values y) ⟨U y, upper y⟩ ⟨p, n, rfl⟩
    have contact (i : I) (y : E) : f (x i) + gain i y ≤ f y := by
      apply le_sub_iff_add_le.mp
      refine csSup_le (ne (x i)) ?_
      rintro _ ⟨p, n, rfl⟩
      let q (k : ℕ) := if k ≤ n then p k else i
      have keep (k : ℕ) (hk : k ≤ n) : q k = p k := ite_eq_left hk
      have last : q (n + 1) = i := ite_eq_right (by omega)
      have hprefix : path q n = path p n := by
        unfold path
        rw [keep 0 (Nat.zero_le _)]
        congr 1
        refine sum_congr rfl fun k hkn => ?_
        have hlt := mem_range.mp hkn
        rw [keep k hlt.le, keep (k + 1) hlt]
      have step : path q (n + 1) = path p n + gain (p n) (x i) := by
        rw [← hprefix]
        unfold path
        rw [sum_range_succ, ← add_assoc, keep n le_rfl, last]
      have hq := below q (n + 1) y
      rw [step, last] at hq
      exact le_sub_iff_add_le.mpr hq
    refine ⟨f, ⟨convex_univ, ?_⟩, LipschitzWith.of_le_add_mul K ?_,
      fun y => csSup_le (ne y) (upper y), ⟨⟨?_, contact⟩, ?_⟩⟩
    · intro y _ z _ a b ha hb hab
      refine csSup_le (ne _) ?_
      rintro _ ⟨p, n, rfl⟩
      have hconv := (hg (p n)).2 (Set.mem_univ y) (Set.mem_univ z) ha hb hab
      have hy := mul_le_mul_of_nonneg_left (below p n y) ha
      have hz := mul_le_mul_of_nonneg_left (below p n z) hb
      have hc := congrArg (fun t : ℝ => t * (path p n - g (p n) (x (p n)))) hab
      simp only [smul_eq_mul] at hconv ⊢
      unfold gain at hy hz ⊢
      linarith only [hconv, hy, hz, hc]
    · intro y z
      refine csSup_le (ne y) ?_
      rintro _ ⟨p, n, rfl⟩
      have hd := (hk (p n)).dist_le_mul y z
      rw [Real.dist_eq] at hd
      have hz := below p n z
      unfold gain at hz ⊢
      linarith only [hz, (le_abs_self _).trans hd]
    · intro i
      simpa [gain, path] using below (fun _ => i) 0 (x i)
    · intro h' hh y
      refine csSup_le (ne y) ?_
      rintro _ ⟨p, n, rfl⟩
      exact template_contact_path_le x g L h' hh.1 hh.2 p n y

end MathlibExt.Analysis.Convex
