/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic

/-!
# Uncertainty of a signed contrast under faulty probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan asks for uniform oracle-average estimation. The
signed contrast, metric constraint and two possible fault patterns considered here are local.
-/

@[expose] public section

namespace MathlibExt.Probability.CorruptedContrastDiameter

variable {X I : Type*} [PseudoMetricSpace X]

/-- **Error envelope from a list of jointly reliable probes.**
At a site $z$, take the lesser of the absolute amplitude cap and all numbers
$e_i+d(z,x_i)$ for the listed probes. An empty list gives the cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan asks about oracle sampling. The metric probe
envelope with nonuniform precision is defined here. -/
noncomputable def roof (B : ℝ) (x : I → X) (e : I → ℝ) : List I → X → ℝ
  | [], _ => B
  | i :: s, z => min (e i + dist z (x i)) (roof B x e s z)

private theorem le_roof (B : ℝ) (x : I → X) (e : I → ℝ) (s : List I) (z : X) (u : ℝ) :
    u ≤ roof B x e s z ↔ u ≤ B ∧ ∀ i ∈ s, u ≤ e i + dist z (x i) := by
  induction s with
  | nil => simp [roof]
  | cons i s ih => simp only [roof, le_min_iff, ih, List.mem_cons, forall_eq_or_imp]; tauto

private theorem slope_min {f g : X → ℝ} (hf : ∀ u v, f u ≤ f v + dist u v)
    (hg : ∀ u v, g u ≤ g v + dist u v) (u v : X) :
    min (f u) (g u) ≤ min (f v) (g v) + dist u v := by
  rcases le_total (f v) (g v) with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (hf u v)
  · rw [min_eq_right h]; exact (min_le_right _ _).trans (hg u v)

private theorem slope (B : ℝ) (x : I → X) (e : I → ℝ) (s : List I) (u v : X) :
    roof B x e s u ≤ roof B x e s v + dist u v := by
  induction s with
  | nil => simp [roof]
  | cons i s ih =>
    unfold roof
    rcases le_total (e i + dist v (x i)) (roof B x e s v) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith [dist_triangle u v (x i)])
    · rw [min_eq_right h]; exact (min_le_right _ _).trans ih

/-- **Largest hidden contrast gap under two possible corruption patterns.**
In a pseudometric space consider real scores with absolute value at most $B≥0$ and
Lipschitz constant at most one. A shared numeric report must match the first score
within $e_i≥0$ on the finite set $A$ and the second on $C$. The probe sites are $x_i$;
outside each score's own reliable set the report is unrestricted. For endpoints $u,v$,
the largest difference of the two signed $u$-minus-$v$ contrasts is twice the lesser
of $d(u,v)$ and the sum of the two endpoint envelopes from the common probes $A∩C$.
This value is attained by two scores and a single report, even if no probe is common.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3, Computational Problem 2.23, p. 24. Vadhan formulates uniform mean estimation. Shared faulty
reports and signed target contrasts are treated here. -/
theorem diameter [DecidableEq I] (B : ℝ) (hB : 0 ≤ B) (x : I → X) (e : I → ℝ)
    (he : ∀ i, 0 ≤ e i) (A C : Finset I) (u v : X) :
    let R := roof B x e (A ∩ C).toList
    let good := fun f : X → ℝ ↦ (∀ z, |f z| ≤ B) ∧ ∀ z w, f z ≤ f w + dist z w
    IsGreatest {d : ℝ | ∃ f g : X → ℝ, ∃ r : I → ℝ, good f ∧ good g ∧
      (∀ i ∈ A, |f (x i) - r i| ≤ e i) ∧ (∀ i ∈ C, |g (x i) - r i| ≤ e i) ∧
      d = (f u - f v) - (g u - g v)} (2 * min (dist u v) (R u + R v)) := by
  dsimp only
  let S := (A ∩ C).toList
  let R := roof B x e S
  have rn (z : X) : 0 ≤ R z := (le_roof _ _ _ _ _ _).2
    ⟨hB, fun i _ ↦ add_nonneg (he i) dist_nonneg⟩
  have data (z : X) := (le_roof B x e S z (R z)).1 le_rfl
  have mem (i : I) : i ∈ S ↔ i ∈ A ∧ i ∈ C := by simp [S]
  let f := fun z ↦ min (R z) (dist z v - R v)
  have bf (z : X) : |f z| ≤ R z := by
    apply abs_le.mpr; constructor
    · apply le_min
      · linarith [rn z]
      · linarith [slope B x e S v z, dist_comm z v]
    · exact min_le_left _ _
  have lf (z w : X) : f z ≤ f w + dist z w :=
    slope_min (g := fun z ↦ dist z v - R v) (slope B x e S)
      (fun a b ↦ by linarith [dist_triangle a b v]) z w
  have ve : f v = -R v := by dsimp [f]; rw [dist_self, zero_sub, min_eq_right (by linarith [rn v])]
  let r := fun i ↦ if i ∈ A ∩ C then (0 : ℝ) else if i ∈ A then f (x i) else -f (x i)
  have bound (i : I) (hi : i ∈ A ∩ C) : |f (x i)| ≤ e i := by
    have h := (data (x i)).2 i ((mem i).2 (Finset.mem_inter.mp hi)); simpa using (bf _).trans h
  constructor
  · refine ⟨f, fun z ↦ -f z, r, ⟨fun z ↦ (bf z).trans (data z).1, lf⟩,
      ⟨fun z ↦ by simpa using (bf z).trans (data z).1,
        fun z w ↦ by linarith [lf w z, dist_comm w z]⟩,
      ?_, ?_, ?_⟩
    · intro i hi; by_cases h : i ∈ A ∩ C
      · simpa only [r, ite_eq_left h, sub_zero, abs_neg] using bound i h
      · simpa only [r, ite_eq_right h, ite_eq_left hi, sub_self, abs_zero] using he i
    · intro i hi; by_cases h : i ∈ A ∩ C
      · simpa only [r, ite_eq_left h, sub_zero, abs_neg] using bound i h
      · have no : i ∉ A := fun a ↦ h (Finset.mem_inter.mpr ⟨a,hi⟩)
        simpa only [r, ite_eq_right h, ite_eq_right no, sub_self, abs_zero] using he i
    · change 2 * min (dist u v) (R u + R v) = (f u - f v) - (-f u - -f v)
      rw [ve]; dsimp [f]; rcases le_total (R u) (dist u v - R v) with h | h
      · rw [min_eq_left h, min_eq_right (by linarith)]; ring
      · rw [min_eq_right h, min_eq_left (by linarith)]; ring
  · rintro _ ⟨a,b,t,⟨ab,al⟩,⟨bb,bl⟩,atA,btC,rfl⟩
    have env (z : X) : (a z - b z) / 2 ≤ R z ∧ (b z - a z) / 2 ≤ R z := by
      rw [show R z = roof B x e S z from rfl]; constructor <;> apply (le_roof _ _ _ _ _ _).2
      all_goals constructor
      · linarith [(abs_le.mp (ab z)).2,(abs_le.mp (bb z)).1]
      · intro i hi; obtain ⟨aa,cc⟩ := (mem i).1 hi
        linarith [al z (x i),bl (x i) z,dist_comm (x i) z,
          (abs_le.mp (atA i aa)).2,(abs_le.mp (btC i cc)).1]
      · linarith [(abs_le.mp (bb z)).2,(abs_le.mp (ab z)).1]
      · intro i hi; obtain ⟨aa,cc⟩ := (mem i).1 hi
        linarith [bl z (x i),al (x i) z,dist_comm (x i) z,
          (abs_le.mp (atA i aa)).1,(abs_le.mp (btC i cc)).2]
    change _ ≤ 2 * min (dist u v) (R u + R v)
    rcases le_total (dist u v) (R u + R v) with h | h
    · rw [min_eq_left h]; linarith [al u v,bl v u,dist_comm v u]
    · rw [min_eq_right h]; linarith [(env u).1,(env v).2]

end MathlibExt.Probability.CorruptedContrastDiameter
