/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.ExtensionScan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite probes for rooted extension counts

Two isomorphic one-arc core states have different attachment laws. We count the conditional
marginals and joint event directly on the finite graph space, without assuming independence.
-/

open Finset MeasureTheory ProbabilityTheory ProbabilityTheory.RootedExtension

namespace MathlibExtTest.RootedExtension

-- The distinguished vertex is an outgoing neighbor of the tail of a single core arc.
private def H : Core 2 := fun e => decide (e.val.1 = 0 ∧ e.val.2 = 1)
private def q : Profile 2 := fun a => decide (a = (false, 0))

-- Four independent coordinates on 32 equally likely atoms. The two possible core arcs have
-- rates 1/2, 1/2; the arcs from vertex 0 to the two outside vertices have rates 1/2, 3/4.
private abbrev Atom := Bool × Bool × Bool × Fin 4
private abbrev Vertex := Fin 2 ⊕ Fin 2

private def graph (w : Atom) : Vertex → Vertex → Bool
  | .inl i, .inl j => if i = 0 ∧ j = 1 then w.1 else if i = 1 ∧ j = 0 then w.2.1 else false
  | .inl i, .inr v => if i = 0 then (if v = 0 then w.2.2.1 else decide (w.2.2.2 ≠ 0)) else false
  | _, _ => false

private def obs (w : Atom) := readSite (Equiv.refl Vertex) (graph w)
private def hit (w : Atom) (v : Fin 2) : Bool :=
  decide ((obs w).2 v ∈ rootedProfiles (obs w).1 H q)

-- Check the reduction to bits against the actual pointed isomorphism test in each state.
private theorem hit_bits (w : Atom) (v : Fin 2) : hit w v =
    (w.1 && !w.2.1 && (if v = 0 then w.2.2.1 else decide (w.2.2.2 ≠ 0))) := by
  rcases w with ⟨a, b, x, y⟩
  cases a <;> cases b <;> cases x <;> fin_cases y <;> fin_cases v <;> decide

private def totals (eligible : Atom → Bool) : ℕ × ℕ × ℕ × ℕ :=
  ((univ.filter fun w => eligible w = true).card,
   (univ.filter fun w => (eligible w && hit w 0) = true).card,
   (univ.filter fun w => (eligible w && hit w 1) = true).card,
   (univ.filter fun w => (eligible w && hit w 0 && hit w 1) = true).card)

-- Exact forward core: 3/8 = (4/8)(6/8). Conditioning on either orientation instead gives
-- 3/16 ≠ (4/16)(6/16). Both use the same unconditional edge product law.
example : totals (fun w => w.1 && !w.2.1) = (8, 4, 6, 3) := by
  unfold totals
  simp only [hit_bits] ; decide

example : totals (fun w => decide (w.1 ≠ w.2.1)) = (16, 4, 6, 3) := by
  unfold totals
  simp only [hit_bits] ; decide

-- Identical empty profiles at a symmetric two-vertex core each count once, not once per
-- relabeling. Requiring a reverse arc instead of its absence rejects the very same profiles.
example : extensionCount (rootedProfiles (fun _ : {e : Fin 2 × Fin 2 // e.1 ≠ e.2} => false)
    (fun _ => false) (fun _ => false)) (fun _ : Fin 2 => fun _ => false) = 2 := by decide

example : extensionCount (rootedProfiles H H (fun a => decide (a = (true, 0))))
    (fun _ : Fin 2 => q) = 0 := by decide

example (B : Finset (Profile 2)) : extensionCount B (Fin.elim0 : Fin 0 → Profile 2) = 0 := by
  simp [extensionCount]

-- The two-candidate joint-tail theorem itself at unequal probabilities. The right side is
-- not 3/8 unless the core is certain; no positivity of the core is needed for this version.
example (ν : Measure (Core 2)) [IsProbabilityMeasure ν] (c : Core 2) (B : Finset (Profile 2))
    (ρ : Fin 2 → Measure (Profile 2)) [∀ j, IsProbabilityMeasure (ρ j)]
    (h₀ : (ρ 0).real (B : Set _) = 1 / 2) (h₁ : (ρ 1).real (B : Set _) = 3 / 4) :
    (ν.prod (Measure.pi ρ)).real {z | z.1 = c ∧ 2 ≤ extensionCount B z.2} =
      ν.real {c} * (3 / 8) := by
  calc _ = ν.real {c} * (Measure.pi ρ).real {x | 2 ≤ extensionCount B x} :=
          measureReal_prod_fst_eq_and_snd_mem ρ ν c {x | 2 ≤ extensionCount B x}
    _ = _ := by
      rw [measureReal_le_extensionCount_eq_poissonBinomialTail]
      have hs : (univ : Finset (Fin 2)).powersetCard 2 = {univ} := by decide
      norm_num [poissonBinomialTail, poissonBinomialPMF, hs, Fin.prod_univ_succ, h₀, h₁]

-- At a zero mean the formal division by zero cannot manufacture a score; even at positive
-- mean the event excludes a zero or negative excess, not just a failing score comparison.
example (n : ℕ) (s : ℝ) : ¬ ScoreAtLeast 0 s n := by simp [ScoreAtLeast]
example (s : ℝ) : ¬ ScoreAtLeast 2 s 2 := by norm_num [ScoreAtLeast, excess]
example (s : ℝ) : ¬ ScoreAtLeast 2 s 1 := by norm_num [ScoreAtLeast, excess]
example (l : ℝ) : prefactor l (switchPoint l) = 1 := by simp [prefactor]
example {l t : ℝ} (h : switchPoint l < t) : prefactor l t =
    Real.sqrt (t + 1) / (Real.sqrt (2 * Real.pi * l) * (t - 1)) := by simp [prefactor, h.not_ge]

-- The closed form of `switchPoint` is the root of `2πl(t - 1)² = t + 1`: the large-excess
-- branch of `prefactor` equals one there, so `score l` is continuous at the switch.
example {l : ℝ} (hl : 0 < l) : Real.sqrt (switchPoint l + 1) /
    (Real.sqrt (2 * Real.pi * l) * (switchPoint l - 1)) = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, Real.sqrt (1 + 16 * Real.pi * l) = r := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [← hr]; exact Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 + 16 * Real.pi * l := by
    rw [← hr]; exact Real.sq_sqrt (by positivity)
  have ha : 0 < 4 * Real.pi * l := by positivity
  have hd : switchPoint l - 1 = (1 + r) / (4 * Real.pi * l) := by
    rw [switchPoint, hr]; ring
  have hd0 : 0 < switchPoint l - 1 := by rw [hd]; exact div_pos (by linarith) ha
  have hdiff : 2 * Real.pi * l * (switchPoint l - 1) ^ 2 - (switchPoint l + 1) =
      (r ^ 2 - (1 + 16 * Real.pi * l)) / (8 * Real.pi * l) := by
    have hs : switchPoint l + 1 = (switchPoint l - 1) + 2 := by ring
    rw [hs, hd]
    field_simp
    ring
  simp only [hr2, sub_self, zero_div, sub_eq_zero] at hdiff
  rw [← hdiff, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * l),
    Real.sqrt_sq hd0.le, div_self (mul_pos (Real.sqrt_pos.mpr (by positivity)) hd0).ne']

end MathlibExtTest.RootedExtension
