/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.KalmansonResistance
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open EndpointMapMultigraph Matrix
open scoped unitInterval

namespace KalmansonResistanceTest

-- The four sides of the square need not be supplied in any particular orientation internally.
example {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e) (conn : (underlyingGraph l r).Connected)
    (D : (underlyingGraph l r).SquareDrawing) {v : Fin 4 → V}
    (h₀ : (D.point (v 0)).1 = 0) (h₁ : (D.point (v 1)).2 = 0)
    (h₂ : (D.point (v 2)).1 = 1) (h₃ : (D.point (v 3)).2 = 1) :
    let R := effectiveResistance l r w
    R (v 0) (v 3) + R (v 1) (v 2) ≤ R (v 0) (v 2) + R (v 1) (v 3) :=
  (le_max_right ..).trans (effectiveResistance_kalmanson l r hw conn D h₀ h₁ h₂ h₃)

-- The metric on a connected graph uses exactly the existing effective resistance.
example {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (l r : E → V) {w : E → ℝ} (hw : ∀ e, 0 < w e) (conn : (underlyingGraph l r).Connected)
    (a b : V) : (effectiveResistanceMetricSpace l r hw conn).dist a b =
      effectiveResistance l r w a b := rfl

-- On the unit-conductance square an opposite pair has resistance 1, an adjacent pair 3/4.
private abbrev next : Fin 4 → Fin 4 := ![1, 2, 3, 0]

private abbrev corners : Fin 4 → I × I := ![(0, 1), (0, 0), (1, 0), (1, 1)]

-- Each side lies in the union of the two color classes of its endpoints.
private noncomputable def color (z : I × I) : Fin 4 :=
  if z.1 = 0 then (if z.2 = 0 then 1 else 0) else (if z.2 = 0 then 2 else 3)

private noncomputable def square : (underlyingGraph id next).SquareDrawing := by
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩)
  have vert (x s t : I) : JoinedIn {z : I × I | z.1 = x} (x, s) (x, t) :=
    ⟨(Path.refl x).prod (PathConnectedSpace.somePath s t), fun _ => rfl⟩
  have horiz (y s t : I) : JoinedIn {z : I × I | z.2 = y} (s, y) (t, y) :=
    ⟨(PathConnectedSpace.somePath s t).prod (Path.refl y), fun _ => rfl⟩
  have side (e : Fin 4) : JoinedIn {z | color z = e ∨ color z = next e}
      (corners e) (corners (next e)) := by
    fin_cases e
    · apply (vert 0 1 0).mono
      intro z hz; change z.1 = 0 at hz
      change color z = 0 ∨ color z = 1
      simp only [color, hz, ite_true]; split <;> simp
    · apply (horiz 0 0 1).mono
      intro z hz; change z.2 = 0 at hz
      change color z = 1 ∨ color z = 2
      simp only [color, hz, ite_true]; split <;> simp
    · apply (vert 1 0 1).mono
      intro z hz; change z.1 = 1 at hz
      change color z = 2 ∨ color z = 3
      simp only [color, hz, one_ne_zero, ite_false]; split <;> simp
    · apply (horiz 1 1 0).mono
      intro z hz; change z.2 = 1 at hz
      change color z = 3 ∨ color z = 0
      simp only [color, hz, one_ne_zero, ite_false]; split <;> simp
  refine ⟨corners, fun u v => {z | color z = u ∨ color z = v}, ?_, ?_, ?_⟩
  · intro u; left; fin_cases u <;> simp [corners, color]
  · intro u v h
    obtain ⟨_, e, he⟩ := (underlyingGraph_adj id next).mp h
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact side e
    · exact (side e).symm.mono fun _ hz => hz.symm
  · intro a b c d hac had hbc hbd
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hz with h | h <;> rcases hz' with k | k <;> grind

private lemma connected : (underlyingGraph id next).Connected := by
  have adj (i : Fin 4) := (underlyingGraph_adj_of_ne id next (e := i)
    (by fin_cases i <;> decide)).reachable
  have fromZero (v : Fin 4) : (underlyingGraph id next).Reachable 0 v := by
    fin_cases v
    · rfl
    · exact adj 0
    · exact (adj 0).trans (adj 1)
    · exact (adj 3).symm
  exact ⟨fun u v => (fromZero u).symm.trans (fromZero v)⟩

-- The drawing supplies all geometric hypotheses on four distinct terminals, not just a
-- conditional specialization of the general inequality.
example : let R := effectiveResistance id next (fun _ => 1)
    max (R 0 1 + R 2 3) (R 0 3 + R 1 2) ≤ R 0 2 + R 1 3 :=
  effectiveResistance_kalmanson id next (fun _ => zero_lt_one) connected square
    (a := 0) (b := 1) (c := 2) (d := 3) rfl rfl rfl rfl

private lemma voltage {s t : Fin 4} (hne : s ≠ t) (f : Fin 4 → ℝ)
    (hf : laplacian id next (fun _ => 1) *ᵥ f = Pi.single s 1 - Pi.single t 1) :
    effectiveResistance id next (fun _ => 1) s t = f s - f t :=
  (effectiveResistance_eq_sub_of_laplacian_mulVec id next (fun _ => zero_le_one) hne hf).1

example : effectiveResistance id next (fun _ => 1) 0 2 = 1 := by
  convert voltage (s := 0) (t := 2) (by decide) ![1, 1 / 2, 0, 1 / 2] ?_ using 1
  · norm_num
  · funext i; fin_cases i <;>
      norm_num [laplacian, orientedIncidence, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.diagonal, Fin.sum_univ_four, next, Pi.single_apply, -Matrix.transpose_of]

example : effectiveResistance id next (fun _ => 1) 0 1 = 3 / 4 := by
  convert voltage (s := 0) (t := 1) (by decide) ![3 / 4, 0, 1 / 4, 1 / 2] ?_ using 1
  · norm_num
  · funext i; fin_cases i <;>
      norm_num [laplacian, orientedIncidence, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.diagonal, Fin.sum_univ_four, next, Pi.single_apply, -Matrix.transpose_of]

-- Four distinct boundary terminals on one side: the path goes from x = 1/5 to x = 4/5.
-- None of these terminals is on the left, right or top side.
private noncomputable def bottom (x : ℝ) : I × I := (Set.projIcc 0 1 zero_le_one x, 0)

private noncomputable def pos (i : Fin 4) : ℝ := (i.val + 1) / 5

private noncomputable def strip (p : I × I) : Fin 4 :=
  if 5 * (p.1 : ℝ) < 2 then 0 else if 5 * (p.1 : ℝ) < 3 then 1
  else if 5 * (p.1 : ℝ) < 4 then 2 else 3

private noncomputable def bottomPath :
    (underlyingGraph (@Fin.castSucc 3) Fin.succ).SquareDrawing := by
  have edges (i : Fin 3) : JoinedIn {p | strip p = i.castSucc ∨ strip p = i.succ}
      (bottom (pos i.castSucc)) (bottom (pos i.succ)) := by
    let S := Set.Icc (pos i.castSucc) (pos i.succ)
    have le : pos i.castSucc ≤ pos i.succ := by fin_cases i <;> norm_num [pos]
    have pc := (convex_Icc (𝕜 := ℝ) _ _).isPathConnected ⟨_, Set.left_mem_Icc.mpr le⟩
    have path : JoinedIn S (pos i.castSucc) (pos i.succ) :=
      pc.joinedIn _ (Set.left_mem_Icc.mpr le) _ (Set.right_mem_Icc.mpr le)
    apply (path.map (f := bottom) (by unfold bottom; fun_prop)).mono
    rintro _ ⟨x, hx, rfl⟩
    change pos i.castSucc ≤ x ∧ x ≤ pos i.succ at hx
    change strip (bottom x) = i.castSucc ∨ strip (bottom x) = i.succ
    have inI : x ∈ Set.Icc (0 : ℝ) 1 := by
      fin_cases i <;> norm_num [pos] at hx <;> constructor <;> linarith
    simp only [strip, bottom, Set.projIcc_of_mem _ inI]
    fin_cases i <;> norm_num [pos] at hx
    · have h₃ : 5 * x < 3 := by linarith
      by_cases h₂ : 5 * x < 2
      · exact Or.inl (if_pos h₂)
      · exact Or.inr (by simp only [if_neg h₂, if_pos h₃])
    · have h₂ : ¬ 5 * x < 2 := by linarith
      have h₄ : 5 * x < 4 := by linarith
      by_cases h₃ : 5 * x < 3
      · exact Or.inl (by simp only [if_neg h₂, if_pos h₃])
      · exact Or.inr (by simp only [if_neg h₂, if_neg h₃, if_pos h₄])
    · have h₂ : ¬ 5 * x < 2 := by linarith
      have h₃ : ¬ 5 * x < 3 := by linarith
      by_cases h₄ : 5 * x < 4
      · exact Or.inl (by simp only [if_neg h₂, if_neg h₃, if_pos h₄])
      · exact Or.inr (by simp only [if_neg h₂, if_neg h₃, if_neg h₄])
  refine ⟨fun i => bottom (pos i), fun u v => {p | strip p = u ∨ strip p = v}, ?_, ?_, ?_⟩
  · intro u; left; fin_cases u <;> norm_num [strip, bottom, pos, Set.coe_projIcc]
  · intro u v h
    obtain ⟨_, e, he⟩ := (underlyingGraph_adj _ _).mp h
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edges e
    · exact (edges e).symm.mono fun _ hz => hz.symm
  · intro a b c d hac had hbc hbd
    exact Set.disjoint_left.mpr (by rintro z (h | h) (k | k) <;> grind)

example : let R := effectiveResistance (@Fin.castSucc 3) Fin.succ (fun _ => 1)
    max (R 0 1 + R 2 3) (R 0 3 + R 1 2) ≤ R 0 2 + R 1 3 := by
  have adj (i : Fin 3) := (underlyingGraph_adj_of_ne (@Fin.castSucc 3) Fin.succ (e := i)
    (by fin_cases i <;> decide)).reachable
  have fromZero (i : Fin 4) : (underlyingGraph (@Fin.castSucc 3) Fin.succ).Reachable 0 i := by
    fin_cases i
    · rfl
    · exact adj 0
    · exact (adj 0).trans (adj 1)
    · exact ((adj 0).trans (adj 1)).trans (adj 2)
  apply effectiveResistance_kalmanson_cyclic _ _ (fun _ => zero_lt_one)
    ⟨fun u v => (fromZero u).symm.trans (fromZero v)⟩ bottomPath (a := 0) (b := 1) (c := 2) (d := 3)
  refine ⟨6/5, 7/5, 8/5, 9/5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    Or.inl ?_⟩
  change (bottom (pos 0), bottom (pos 1), bottom (pos 2), bottom (pos 3)) = _
  norm_num [bottom, pos, UnitSquare.perimeter, Prod.ext_iff, Subtype.ext_iff, Set.coe_projIcc]

end KalmansonResistanceTest
