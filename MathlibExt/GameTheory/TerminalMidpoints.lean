/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Order.FixedPoints
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

public section

namespace MathlibExt.GameTheory.TerminalMidpoints

open Finset Set Relation
variable {V : Type*}

/-- **Terminal-normalized midpoint costs.** In a directed game graph, $S(v)$ is the finite
set of positions available from $v$. A cost assigns real numbers in $[0,1]$ to vertices,
with cost zero at the blue terminal and one at the red terminal. At every other position
there are successors attaining the lowest and highest costs, and their arithmetic mean is
the cost of that position. No equation is imposed on moves out of a terminal.

Source: A. J. Lazarus, D. E. Loeb, J. G. Propp and D. Ullman, [*Richman Games*](https://arxiv.org/pdf/math/9502222),
arXiv:math/9502222v1 (9 February 1995), §2, definition preceding Theorem 1, p. 4. -/
@[expose] def IsCost (S : V → Finset V) (blue red : V) (f : V → ℝ) : Prop :=
  f blue = 0 ∧ f red = 1 ∧ (∀ v, f v ∈ Set.Icc 0 1) ∧ ∀ v, v ≠ blue → v ≠ red →
    ∃ l ∈ S v, ∃ u ∈ S v, (∀ w ∈ S v, f l ≤ f w ∧ f w ≤ f u) ∧ 2*f v = f l + f u

private theorem cost_exists (S : V → Finset V) (b r : V) (br : b ≠ r)
    (out : ∀ v, v ≠ b → v ≠ r → (S v).Nonempty) : ∃ f, IsCost S b r f := by
  classical
  let U := Set.Icc (0 : ℝ) 1
  let A (m : V → U) (v : V) : U :=
    if hb : v = b then ⟨0,by change 0 ≤ (0 : ℝ) ∧ 0 ≤ (1 : ℝ); norm_num⟩ else
    if hr : v = r then ⟨1,by change (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1; norm_num⟩ else
    let h := out v hb hr
    let z := fun x => (m x).val
    ⟨((S v).inf' h z + (S v).sup' h z)/2,by
      obtain ⟨l,_,hl⟩ := exists_mem_eq_inf' h z
      obtain ⟨u,_,hu⟩ := exists_mem_eq_sup' h z
      rw [hl,hu]; constructor <;> dsimp only [z] <;>
        linarith [(m l).2.1,(m u).2.1,(m l).2.2,(m u).2.2]⟩
  have mono : Monotone A := by
    intro x y h v
    by_cases hb : v = b
    · simp [A,hb]
    by_cases hr : v = r
    · simp [A,hr,Ne.symm br]
    simp only [A,dite_eq_right hb,dite_eq_right hr,Subtype.mk_le_mk]
    apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
    apply add_le_add
    · exact le_inf' _ _ fun w hw => (inf'_le _ hw).trans (h w)
    · exact sup'_le _ _ fun w hw =>
        (show (x w).val ≤ (y w).val from h w).trans (le_sup' (fun t => (y t).val) hw)
  let F : (V → U) →o (V → U) := ⟨A,mono⟩
  let f := F.lfp
  have fixed (v) : A f v = f v := congrFun F.map_lfp v
  refine ⟨fun v => (f v).val,?_,?_,fun v => (f v).property,?_⟩
  · change (f b).val = 0; rw [← fixed b]; simp [A]
  · change (f r).val = 1; rw [← fixed r]; simp [A,Ne.symm br]
  · intro v hb hr
    let z := fun x => (f x).val
    obtain ⟨l,hl,el⟩ := exists_mem_eq_inf' (out v hb hr) z
    obtain ⟨u,hu,eu⟩ := exists_mem_eq_sup' (out v hb hr) z
    refine ⟨l,hl,u,hu,?_,?_⟩
    · intro w hw; change z l ≤ z w ∧ z w ≤ z u
      rw [← el, ← eu]; exact ⟨inf'_le _ hw,le_sup' _ hw⟩
    · have e := congrArg Subtype.val (fixed v)
      simp only [A,dite_eq_right hb,dite_eq_right hr] at e
      change ((S v).inf' _ z + (S v).sup' _ z)/2 = z v at e
      change 2*z v = z l + z u; rw [el,eu] at e; linarith

private theorem compare [Finite V] (S : V → Finset V) (b r : V)
    (reach : ∀ v, ∃ z, (z = b ∨ z = r) ∧ ReflTransGen (fun i j => j ∈ S i) v z)
    (f g : V → ℝ) (F : IsCost S b r f) (G : IsCost S b r g) : ∀ x, f x ≤ g x := by
  classical
  let _ := Fintype.ofFinite V
  intro x; by_contra! bad
  have : Nonempty V := ⟨x⟩
  obtain ⟨m,_,hm⟩ := exists_max_image (univ : Finset V) (fun t => f t-g t) univ_nonempty
  let δ := f m-g m
  have ub (i) : f i-g i ≤ δ := hm i (mem_univ _)
  have pos : 0 < δ := (sub_pos.mpr bad).trans_le (ub x)
  let D := univ.filter fun i => f i-g i = δ
  have mem (i) : i ∈ D ↔ f i-g i = δ := by simp [D]
  obtain ⟨a,ha,minimal⟩ := exists_min_image D f ⟨m,(mem m).2 rfl⟩
  let P i := f i-g i = δ ∧ f i = f a
  have closed i (pi : P i) j (edge : j ∈ S i) : P j := by
    obtain ⟨top,level⟩ := pi
    have nb : i ≠ b := by rintro rfl; rw [F.1,G.1] at top; linarith
    have nr : i ≠ r := by rintro rfl; rw [F.2.1,G.2.1] at top; linarith
    obtain ⟨l,hl,u,hu,ex,ef⟩ := F.2.2.2 i nb nr
    obtain ⟨s,hs,t,ht,ey,eg⟩ := G.2.2.2 i nb nr
    have e1 := (ex s hs).1; have e2 := (ey u hu).2
    have sl : f s-g s = δ := by linarith [ub s,ub u]
    have ls : f l = f s := by linarith [ub s,ub u]
    have lower := minimal s ((mem s).2 sl)
    have order := (ex u hu).1
    have fl : f l = f i := by linarith
    have fu : f u = f i := by linarith
    have gl : g s = g i := by linarith
    have gu : g t = g i := by linarith
    have fj := ex j edge; have gj := ey j edge
    exact ⟨by linarith [fj.1,fj.2,gj.1,gj.2],by linarith [fj.1,fj.2]⟩
  obtain ⟨z,hz,p⟩ := reach a
  have endP : P z := by
    clear hz
    induction p with
    | refl => exact ⟨(mem a).mp ha,rfl⟩
    | tail _ h ih => exact closed _ ih _ h
  have gap := endP.1
  rcases hz with rfl | rfl
  · rw [F.1,G.1] at gap; linarith
  · rw [F.2.1,G.2.1] at gap; linarith

/-- **The terminal midpoint equation has a unique cost vector.** Take a finite directed graph
with distinct blue and red terminals. Assume every vertex has a directed path to at least one
of them; cycles and self-loops are allowed. There is exactly one cost in $[0,1]$ per vertex
with blue cost $0$, red cost $1$, and each nonterminal cost halfway between the smallest and
largest costs among its legal successors. This is the fair-coin update when one player chooses
a cheapest successor and the other a most expensive one.

Source: A. J. Lazarus, D. E. Loeb, J. G. Propp and D. Ullman, [*Richman Games*](https://arxiv.org/pdf/math/9502222),
arXiv:math/9502222v1 (9 February 1995), §2, Theorems 1 and 3, pp. 4–6 (cost equations). -/
theorem exists_unique_cost [Finite V] (S : V → Finset V) (b r : V) (br : b ≠ r)
    (reach : ∀ v, ∃ z, (z = b ∨ z = r) ∧ ReflTransGen (fun i j => j ∈ S i) v z) :
    ∃! f, IsCost S b r f := by
  classical
  let _ := Fintype.ofFinite V
  have out v (hb : v ≠ b) (hr : v ≠ r) : (S v).Nonempty := by
    obtain ⟨z,hz,hp⟩ := reach v
    rcases hp.cases_head with h|⟨w,hw,_⟩
    · rcases hz with rfl|rfl <;> contradiction
    · exact ⟨w,hw⟩
  obtain ⟨f,hf⟩ := cost_exists S b r br out
  exact ⟨f,hf,fun g hg => funext fun x => le_antisymm (compare S b r reach g f hg hf x)
    (compare S b r reach f g hf hg x)⟩

end MathlibExt.GameTheory.TerminalMidpoints
