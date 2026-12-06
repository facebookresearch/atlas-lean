/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognitionDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open IntervalNumberAtMostK (IntervalNumberAtMostKInstance Graph WellFormed)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : IntervalNumberAtMostKInstance) :
    unitTwoIntervalGraphRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ UnitTwoIntervalGraphRecognitionFeasible i := by
  simp [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`. -/
private abbrev edge : IntervalNumberAtMostKInstance := (2, [(0, 1)])

/-- The star `K_{1,5}` with centre `0`. -/
private abbrev star : IntervalNumberAtMostKInstance :=
  (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)])

/-- Both vertices of the edge get `[0, 1]` and `[5, 6]`: each vertex's two intervals are
disjoint and the two vertices meet; the decision problem accepts the edge. -/
example : unitTwoIntervalGraphRecognitionDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  have hf : UnitTwoIntervalGraphRecognitionFeasible edge := by
    refine ⟨fun _ => ![0, 5], fun v => ?_, fun u v huv => ?_⟩
    · ext x
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_Icc,
        Set.mem_empty_iff_false, iff_false]
      intro h
      linarith [h.1.2, h.2.1]
    · have hadj : (Graph edge).Adj u v := by
        fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]
      simp only [hadj, true_iff]
      exact ⟨0, Set.mem_iUnion.2 ⟨0, by simp⟩, Set.mem_iUnion.2 ⟨0, by simp⟩⟩
  simp [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- Two closed unit intervals with no common point are separated by more than their length. -/
private theorem disjoint_units {x y : ℝ}
    (h : ¬ (Set.Icc x (x + 1) ∩ Set.Icc y (y + 1)).Nonempty) : x + 1 < y ∨ y + 1 < x := by
  by_contra hc
  push Not at hc
  exact h ⟨max x y, ⟨le_max_left _ _, max_le (by linarith) hc.1⟩,
    ⟨le_max_right _ _, max_le hc.2 (by linarith)⟩⟩

/-- Three pairwise disjoint closed unit intervals cannot all meet one closed unit interval. -/
private theorem three_units {w x y z px py pz : ℝ}
    (hx : px ∈ Set.Icc x (x + 1)) (hy : py ∈ Set.Icc y (y + 1)) (hz : pz ∈ Set.Icc z (z + 1))
    (hwx : px ∈ Set.Icc w (w + 1)) (hwy : py ∈ Set.Icc w (w + 1))
    (hwz : pz ∈ Set.Icc w (w + 1))
    (dxy : x + 1 < y ∨ y + 1 < x) (dxz : x + 1 < z ∨ z + 1 < x)
    (dyz : y + 1 < z ∨ z + 1 < y) : False := by
  simp only [Set.mem_Icc] at hx hy hz hwx hwy hwz
  rcases dxy with h1 | h1 <;> rcases dxz with h2 | h2 <;> rcases dyz with h3 | h3 <;> linarith

/-- Among any five leaves coloured by two centre intervals, three share one. -/
private theorem pigeon : ∀ K : Fin 5 → Fin 2, ∃ a b c : Fin 5, a < b ∧ b < c ∧ K a = K b ∧
    K b = K c := by
  decide

/-- `K_{1,5}` is not a unit 2-interval graph: the five leaves have pairwise disjoint unit
intervals, each meeting one of the centre's two unit intervals, so three of them meet the same
one, which three disjoint unit intervals cannot do. -/
private theorem star_infeasible : ¬ UnitTwoIntervalGraphRecognitionFeasible star := by
  rintro ⟨l, -, hl⟩
  have hadj : ∀ u v : Fin 6, (Graph star).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := fun u v => by
    fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hmeet : ∀ v : Fin 6, v ≠ 0 → ∃ k j : Fin 2, ∃ p : ℝ,
      p ∈ Set.Icc (l 0 k) (l 0 k + 1) ∧ p ∈ Set.Icc (l v j) (l v j + 1) := by
    intro v hv
    obtain ⟨p, hp0, hpv⟩ := (hl 0 v (Ne.symm hv)).1 ((hadj 0 v).2 ⟨Ne.symm hv, Or.inl rfl⟩)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hp0
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hpv
    exact ⟨k, j, p, hk, hj⟩
  have hdisj : ∀ u v : Fin 6, u ≠ 0 → v ≠ 0 → u ≠ v → ∀ j j' : Fin 2,
      l u j + 1 < l v j' ∨ l v j' + 1 < l u j := by
    intro u v hu hv huv j j'
    apply disjoint_units
    rintro ⟨p, hpu, hpv⟩
    have hna : ¬ (Graph star).Adj u v := fun h => by
      rcases ((hadj u v).1 h).2 with h' | h'
      · exact hu h'
      · exact hv h'
    exact hna ((hl u v huv).2 ⟨p, Set.mem_iUnion.2 ⟨j, hpu⟩, Set.mem_iUnion.2 ⟨j', hpv⟩⟩)
  choose k j p hk hj using hmeet
  obtain ⟨a, b, c, hab, hbc, e1, e2⟩ :=
    pigeon fun i => k i.succ (Fin.succ_ne_zero i)
  have hne : ∀ x y : Fin 5, x < y → x.succ ≠ y.succ := fun x y h e =>
    absurd (Fin.succ_injective _ e) h.ne
  have hkb := hk b.succ (Fin.succ_ne_zero b)
  have hkc := hk c.succ (Fin.succ_ne_zero c)
  rw [← e1] at hkb
  rw [← e2, ← e1] at hkc
  exact three_units (hj a.succ (Fin.succ_ne_zero a)) (hj b.succ (Fin.succ_ne_zero b))
    (hj c.succ (Fin.succ_ne_zero c)) (hk a.succ (Fin.succ_ne_zero a)) hkb hkc
    (hdisj _ _ (Fin.succ_ne_zero a) (Fin.succ_ne_zero b) (hne a b hab) _ _)
    (hdisj _ _ (Fin.succ_ne_zero a) (Fin.succ_ne_zero c) (hne a c (hab.trans hbc)) _ _)
    (hdisj _ _ (Fin.succ_ne_zero b) (Fin.succ_ne_zero c) (hne b c hbc) _ _)

/-- The decision problem rejects the well-formed star `K_{1,5}`. -/
example : WellFormed star ∧ unitTwoIntervalGraphRecognitionDec (bitEncode star) = false :=
  ⟨by unfold WellFormed; decide,
    by simp [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, star_infeasible]⟩

/-- Malformed: a self-loop. The graph drops it, leaving one vertex, so the feasibility predicate
accepts the instance; `WellFormed` rejects it. -/
example : UnitTwoIntervalGraphRecognitionFeasible
      ((1, [(0, 0)]) : IntervalNumberAtMostKInstance) ∧
    unitTwoIntervalGraphRecognitionDec
      (bitEncode ((1, [(0, 0)]) : IntervalNumberAtMostKInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : IntervalNumberAtMostKInstance) := by
    unfold WellFormed; decide
  refine ⟨⟨fun _ => ![0, 5], fun v => ?_, fun u v huv => absurd (Subsingleton.elim u v) huv⟩,
    by simp [unitTwoIntervalGraphRecognitionDec, bitDecode_bitEncode, hw]⟩
  ext x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_inter_iff, Set.mem_Icc,
    Set.mem_empty_iff_false, iff_false]
  intro h
  linarith [h.1.2, h.2.1]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : unitTwoIntervalGraphRecognitionDec [true] = false := by
  have h : bitDecode (α := IntervalNumberAtMostKInstance) [true] = none := rfl
  simp [unitTwoIntervalGraphRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.UnitTwoIntervalGraphRecognition
