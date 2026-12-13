/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Circle coordinates on the interval with its reciprocal sequence collapsed

The selected-gap paths are obtained by pasting two maps into the quotient. Their agreement
on the frontier accounts for continuity at the accumulation point as well as at finite seams.
-/

public noncomputable section
open Set Function Topology Filter unitInterval FundamentalGroup
namespace ReciprocalCollapse

/- The endpoints are indexed from one, with the indexing variable starting at zero. -/
@[expose] def endpoint (n : ℕ) : I := ⟨1 / (n + 1 : ℝ), by
  constructor
  · positivity
  · exact (div_le_one (by positivity : 0 < (n : ℝ) + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

@[expose] def marks : Set I := insert 0 (range endpoint)

/-- **The quotient of the interval that collapses the convergent reciprocal sequence.**
In $[0,1]$, identify zero and every $1/(n + 1)$ for $n\ge0$ in a single class. Every
point outside this set remains in a class by itself. Use the usual topology on the interval
and its quotient topology on the set of classes.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.1, Exercise 26, printed p. 133, for the pair and its point-collapse quotient. -/
@[expose] def collapse : Setoid I where
  r x y := x = y ∨ x ∈ marks ∧ y ∈ marks
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun h => Or.inr h.symm),
    fun h k => by rcases h with rfl | h <;> rcases k with rfl | k <;> tauto⟩

def base : Quotient collapse := Quotient.mk collapse 0
private lemma marked {x : I} (hx : x ∈ marks) : Quotient.mk collapse x = base :=
  Quotient.sound (Or.inr ⟨hx,Or.inl rfl⟩)
private lemma anti : StrictAnti endpoint := by
  intro i j hij; change 1 / ((j:ℝ)+1) < 1 / ((i:ℝ)+1)
  exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
private lemma endpoint_pos (n : ℕ) : 0 < endpoint n := by change (0 : ℝ) < 1 / _; positivity
private lemma endpoint_zero : endpoint 0 = 1 := Subtype.ext (by norm_num [endpoint])
private def gap (n : ℕ) := Ioo (endpoint (n + 1)) (endpoint n)
private lemma exclusive {i j : ℕ} {x : I} (hi : x ∈ gap i) (hj : x ∈ gap j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((anti.antitone (Nat.succ_le_of_lt h)).not_gt (hi.1.trans hj.2))
  · exact h
  · exact False.elim ((anti.antitone (Nat.succ_le_of_lt h)).not_gt (hj.1.trans hi.2))
private lemma mark_not_gap {x : I} (hx : x ∈ marks) (n : ℕ) : x ∉ gap n := by
  rcases hx with rfl | ⟨k,rfl⟩
  · exact fun h => (endpoint_pos _).not_gt h.1
  · by_cases h : k ≤ n
    · exact fun e => (anti.antitone h).not_gt e.2
    · exact fun e => (anti.antitone (Nat.succ_le_of_lt (lt_of_not_ge h))).not_gt e.1
private lemma covering {x : I} (hx : x ∉ marks) : ∃ n, x ∈ gap n := by
  have hp : (0 : ℝ) < x.val := lt_of_le_of_ne x.2.1 (fun e => hx (Or.inl (Subtype.ext e.symm)))
  have hn : ∃ n, endpoint n < x := by
    exact ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp))).exists
  let k := Nat.find hn
  have hk : endpoint k < x := Nat.find_spec hn
  have hk0 : k ≠ 0 := fun e => by
    rw [e,endpoint_zero] at hk; exact (unitInterval.le_one x).not_gt hk
  obtain ⟨n,he⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨n, by simpa only [he] using hk,
    lt_of_le_of_ne (le_of_not_gt (Nat.find_min hn (show n < k by omega))) ?_⟩
  exact fun e => hx (Or.inr ⟨n,e.symm⟩)

lemma isClosed_marks : IsClosed marks := by
  have e : marksᶜ = ⋃ n, gap n := by
    ext x; exact ⟨fun hx => mem_iUnion.mpr (covering hx), fun h hx => by
        obtain ⟨n,hn⟩ := mem_iUnion.mp h; exact mark_not_gap hx n hn⟩
  exact isOpen_compl_iff.mp (e ▸ isOpen_iUnion (fun _ => isOpen_Ioo))

private def active (S : Set ℕ) : Set I := ⋃ i ∈ S, gap i
private lemma open_active (S : Set ℕ) : IsOpen (active S) := isOpen_biUnion fun _ _ => isOpen_Ioo
private lemma frontier_marked (S : Set ℕ) : frontier (active S) ⊆ marks := by
  intro x hx; by_contra h
  obtain ⟨n,hn⟩ := covering h
  by_cases hs : n ∈ S
  · exact hx.2 ((open_active S).interior_eq.symm ▸ mem_iUnion₂.mpr ⟨n,hs,hn⟩)
  · have dis : Disjoint (active S) (gap n) := Set.disjoint_left.mpr (fun y hy hy' => by
      obtain ⟨k,hk,e⟩ := mem_iUnion₂.mp hy; exact hs (exclusive e hy' ▸ hk))
    exact Set.disjoint_left.mp (dis.frontier_left isOpen_Ioo) hx hn

private def travel (S : Set ℕ) : C(I, Quotient collapse) := by
  classical
  exact ⟨(active S).piecewise (Quotient.mk collapse) (fun _ => base),
    Continuous.piecewise (fun x hx => marked (frontier_marked S hx))
      continuous_quotient_mk' continuous_const⟩
private lemma travel_marked (S : Set ℕ) {x : I} (hx : x ∈ marks) : travel S x = base := by
  classical
  change (if x ∈ active S then _ else _) = _; split_ifs <;> first | exact marked hx | rfl
private def circuit (S : Set ℕ) : Path base base where
  toFun := travel S
  continuous_toFun := (travel S).continuous
  source' := travel_marked S (Or.inl rfl)
  target' := travel_marked S (Or.inr ⟨0, endpoint_zero⟩)

private def ramp (n : ℕ) (t : I) : ℝ := (projIcc 0 1 zero_le_one
  ((t.val - (endpoint (n + 1)).val) / ((endpoint n).val - (endpoint (n + 1)).val))).val
private lemma cont_ramp (n : ℕ) : Continuous (ramp n) := by
  unfold ramp; apply continuous_subtype_val.comp; apply continuous_projIcc.comp; fun_prop
private lemma run_left (n : ℕ) (t : I) (h : t ≤ endpoint (n + 1)) : ramp n t = 0 := by
  have hn : (endpoint (n + 1)).val < (endpoint n).val := anti (Nat.lt_succ_self _)
  have ht : t.val ≤ (endpoint (n + 1)).val := h
  unfold ramp
  rw [projIcc_of_le_left _
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr hn.le))]
private lemma run_right (n : ℕ) (t : I) (h : endpoint n ≤ t) : ramp n t = 1 := by
  have hn : (endpoint (n + 1)).val < (endpoint n).val := anti (Nat.lt_succ_self _)
  have hh : (endpoint n).val ≤ t.val := h
  have e : 1 ≤ (t.val - (endpoint (n + 1)).val) / ((endpoint n).val - (endpoint (n + 1)).val) :=
    (le_div_iff₀ (sub_pos.mpr hn)).mpr (by linarith)
  unfold ramp; rw [projIcc_of_right_le _ e]
private def wrapped (n : ℕ) (t : I) : UnitAddCircle := (ramp n t : ℝ)
private lemma outside (n : ℕ) {t : I} (h : t ∉ gap n) : wrapped n t = 0 := by
  unfold wrapped
  by_cases e : t ≤ endpoint (n + 1)
  · rw [run_left n t e]; rfl
  · have hh : endpoint n ≤ t := le_of_not_gt (fun h' => h ⟨lt_of_not_ge e,h'⟩)
    rw [run_right n t hh]; exact AddCircle.coe_period _

private def readGap (n : ℕ) : C(Quotient collapse, UnitAddCircle) := ⟨Quotient.lift (wrapped n) (by
    intro x y h; rcases h with rfl | h; · rfl
    exact (outside n (mark_not_gap h.1 n)).trans (outside n (mark_not_gap h.2 n)).symm),
    ((AddCircle.continuous_mk' 1).comp (cont_ramp n)).quotient_lift _⟩

private lemma readGap_base (n : ℕ) : readGap n base = 0 :=
  outside n (mark_not_gap (Or.inl rfl : (0 : I) ∈ marks) n)

/-- **Each gap gives an integer winding coordinate after abelianization.**
Put $A=\{0\}\cup\{1/(k+1):k\ge0\}$ and $Y=[0,1]/A$, based at the collapsed point.
The $n$th detector winds once positively across $[1/(n+2),1/(n+1)]$ and is zero outside
that interval. It induces a homomorphism from the abelianization of $\pi_1(Y)$ to $\mathbb Z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49, for coordinate retractions and windings on the
shrinking wedge. The detector on this interval quotient and its abelian factorization are derived
here for the nonisomorphism posed in §2.1, Exercise 26, p. 133. -/
def winding (n : ℕ) : Group.Abelianization (FundamentalGroup (Quotient collapse) base) →*
    Multiplicative ℤ := by
  exact Group.Abelianization.lift <|
    (AddCircle.windingNumberIso (p := 1) (readGap n base)).toMonoidHom.comp
      (FundamentalGroup.map (readGap n) base)

/-- **Independent binary windings survive in the abelianized loop group.**
In $Y=[0,1]/A$, where $A=\{0\}\cup\{1/(k+1):k\ge0\}$ collapses to the basepoint, choose
any $S\subseteq\mathbb N$. Traverse $(1/(n+2),1/(n+1))$ from left to right for $n\in S$;
stay at the basepoint on omitted gaps. The resulting abelianized loop class has winding one
on each selected gap and zero on every other gap.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Example 1.25, p. 49, for one shrinking-wedge loop with prescribed
integer windings. The binary classes in this abelianized quotient loop group are derived here
for the nonisomorphism posed in §2.1, Exercise 26, p. 133. -/
def selector (S : Set ℕ) : Group.Abelianization (FundamentalGroup (Quotient collapse) base) :=
  Group.Abelianization.of (FundamentalGroup.fromPath (.mk (circuit S)))

open Classical in
lemma winding_selector (S : Set ℕ) (n : ℕ) :
    ((winding n) (selector S)).toAdd = if n ∈ S then 1 else 0 := by
  let f := readGap n
  let g (t : I) : ℝ := if n ∈ S then ramp n t else 0
  let G : C(I, ℝ) := ⟨g, continuous_if_const _ (fun _ => cont_ramp n) (fun _ => continuous_const)⟩
  have eq (t : I) : (g t : UnitAddCircle) = f (travel S t) := by
    change _ = f (if t ∈ active S then Quotient.mk collapse t else base)
    split_ifs with h
    · change _ = wrapped n t
      obtain ⟨k,hk,ht⟩ := mem_iUnion₂.mp h
      by_cases e : n ∈ S
      · simp [g,e,wrapped]
      · rw [outside n (fun hn => e (exclusive ht hn ▸ hk))]; simp [g,e]
    · rw [readGap_base]; by_cases e : n ∈ S
      · have ho : t ∉ gap n := fun hn => h (mem_iUnion₂.mpr ⟨n,e,hn⟩)
        simpa [g,e,wrapped] using outside n ho
      · simp [g,e]
  let γ := (circuit S).map f.continuous
  have lift := AddCircle.windingNumber_eq_div (p := 1) γ G (funext eq)
  have h0 := run_left n 0 (unitInterval.nonneg _)
  have h1 := run_right n 1 (unitInterval.le_one _)
  change AddCircle.windingNumber (FundamentalGroup.fromPath (.mk γ)) = _
  by_cases e : n ∈ S <;> simpa [G, g, e, h0, h1] using lift

theorem selector_injective : Injective selector := by
  classical
  intro S T h; ext n
  have e := congrArg (fun v => (winding n v).toAdd) h
  simp only [winding_selector] at e; split_ifs at e <;> tauto

end ReciprocalCollapse
