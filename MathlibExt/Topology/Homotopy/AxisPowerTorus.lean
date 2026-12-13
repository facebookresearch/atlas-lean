/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-! # Identifying points of the two coordinate circles by powers -/
noncomputable section
open Set Function Topology
namespace AxisPowerTorus

@[expose] public def axes : Set (UnitAddCircle × UnitAddCircle) := {z | z.2 = 0 ∨ z.1 = 0}

private lemma closed_axes : IsClosed axes :=
  (isClosed_eq continuous_snd continuous_const).union (isClosed_eq continuous_fst continuous_const)

private def power (m n : ℕ) : C(UnitAddCircle × UnitAddCircle, UnitAddCircle × UnitAddCircle) :=
  ⟨fun z ↦ (m • z.1, n • z.2), by fun_prop⟩

public def axisSetoid (m n : ℕ) : Setoid (UnitAddCircle × UnitAddCircle) where
  r a b := a = b ∨ (a ∈ axes ∧ b ∈ axes ∧ power m n a = power m n b)
  iseqv := ⟨fun _ ↦ Or.inl rfl, by
    rintro a b (rfl | ⟨ha, hb, e⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨hb, ha, e.symm⟩, by
    rintro a b c (rfl | ⟨ha, hb, e⟩) h
    · exact h
    · rcases h with rfl | ⟨_, hc, f⟩
      · exact Or.inr ⟨ha, hb, e⟩
      · exact Or.inr ⟨ha, hc, e.trans f⟩⟩

/-- **The torus quotient by rotations on the two coordinate circles.**
On the horizontal circle identify points with equal $m$-fold multiples, and on the
vertical circle identify points with equal $n$-fold multiples. The two zero fibers
meet at the vertex. Every point off the two axes stays in a singleton class.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156; the exercise takes $m, n$ positive. -/
public def Space (m n : ℕ) := Quotient (axisSetoid m n)

public instance quotientTopology (m n : ℕ) : TopologicalSpace (Space m n) :=
  inferInstanceAs (TopologicalSpace (Quotient (axisSetoid m n)))

public def project (m n : ℕ) : C(UnitAddCircle × UnitAddCircle, Space m n) :=
  ⟨Quotient.mk _, continuous_quotient_mk'⟩

public theorem quotient_map (m n : ℕ) : IsQuotientMap (project m n) := isQuotientMap_quotient_mk'

public theorem project_eq (m n : ℕ) (a b : UnitAddCircle × UnitAddCircle) :
    project m n a = project m n b ↔ a = b ∨
      (a ∈ axes ∧ b ∈ axes ∧ m • a.1 = m • b.1 ∧ n • a.2 = n • b.2) := by
  rw [show project m n a = project m n b ↔ (axisSetoid m n).r a b from Quotient.eq]
  change (_ ∨ (_ ∧ _ ∧ (_, _) = (_, _))) ↔ _
  simp only [Prod.mk.injEq]

public instance compact (m n : ℕ) : CompactSpace (Space m n) :=
  (quotient_map m n).surjective.compactSpace (project m n).continuous
public instance pathConnected (m n : ℕ) : PathConnectedSpace (Space m n) :=
  (quotient_map m n).surjective.pathConnectedSpace (project m n).continuous

private lemma power_eq {m : ℕ} (hm : 0 < m) (x y : UnitAddCircle) :
    m • x = m • y ↔ ∃ i < m, (((i : ℝ) / m : ℝ) : UnitAddCircle) = x-y := by
  rw [← sub_eq_zero, ← smul_sub]; simpa only [mul_one] using
    (AddCircle.nsmul_eq_zero_iff (p := (1:ℝ)) (u := x-y) hm)

/-- **Only the prescribed rotations identify points on each coordinate circle.**
Two points of the horizontal circle have the same image exactly when they differ by an
integral multiple of $1/m$ turns. On the vertical circle the step is $1/n$ turns instead.

Source: Follows A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 9(d), p. 156, for the definition of the quotient. -/
public theorem rotations {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (x y : UnitAddCircle) :
    (project m n (x, 0) = project m n (y, 0) ↔
      ∃ i < m, (((i : ℝ) / m : ℝ) : UnitAddCircle) = x - y) ∧
    (project m n (0, x) = project m n (0, y) ↔
      ∃ j < n, (((j : ℝ) / n : ℝ) : UnitAddCircle) = x - y) := by
  rw [← power_eq hm, ← power_eq hn, project_eq, project_eq]
  constructor
  · constructor
    · rintro (e | ⟨_, _, h, _⟩); exacts [congrArg (fun p ↦ m • p.1) e, h]
    · intro h; exact Or.inr ⟨Or.inl rfl, Or.inl rfl, h, rfl⟩
  · constructor
    · rintro (e | ⟨_, _, _, h⟩); exacts [congrArg (fun p ↦ n • p.2) e, h]
    · intro h; exact Or.inr ⟨Or.inr rfl, Or.inr rfl, rfl, h⟩

private lemma same_power (m n : ℕ) : FactorsThrough (power m n) (project m n) := by
  intro a b eq
  rcases (Quotient.exact eq : (axisSetoid m n).r a b) with rfl | ⟨_, _, h⟩
  · rfl
  · exact h

public def readPowers (m n : ℕ) : C(Space m n, UnitAddCircle × UnitAddCircle) :=
  (quotient_map m n).lift (power m n) (same_power m n)

@[simp] public theorem readPowers_project (m n : ℕ) (a : UnitAddCircle × UnitAddCircle) :
    readPowers m n (project m n a) = (m • a.1, n • a.2) := by
  unfold readPowers
  exact DFunLike.congr_fun ((quotient_map m n).lift_comp (power m n) (same_power m n)) a

public def axesPower (m n : ℕ) : C(axes, axes) :=
  ⟨fun z ↦ ⟨power m n z.val, z.2.elim (fun h ↦ Or.inl (by simp [power, h]))
    (fun h ↦ Or.inr (by simp [power, h]))⟩, by fun_prop⟩

public theorem axesPower_val (m n : ℕ) (x : axes) :
    (axesPower m n x).val = (m • x.val.1, n • x.val.2) := by unfold axesPower power; rfl

private lemma divides (m : ℕ) (hm : 0 < m) (x : UnitAddCircle) : ∃ u, m • u = x := by
  refine ⟨DivisibleBy.div x (m : ℤ), ?_⟩
  simpa using (DivisibleBy.div_cancel (n := (m : ℤ)) x (by exact_mod_cast hm.ne'))

public theorem axesPower_quotient {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : IsQuotientMap
    (axesPower m n) := by
  have : CompactSpace axes := isCompact_iff_compactSpace.mp closed_axes.isCompact
  apply IsQuotientMap.of_surjective_continuous _ (axesPower m n).continuous
  rintro ⟨⟨x, y⟩, h⟩; rcases h with hy | hx
  · change y = 0 at hy; subst y; obtain ⟨u, hu⟩ := divides m hm x
    exact ⟨⟨(u, 0), Or.inl rfl⟩, Subtype.ext (Prod.ext hu (smul_zero _))⟩
  · change x = 0 at hx; subst x; obtain ⟨u, hu⟩ := divides n hn y
    exact ⟨⟨(0, u), Or.inr rfl⟩, Subtype.ext (Prod.ext (smul_zero _) hu)⟩

private def raw (m n : ℕ) : C(axes, Space m n) :=
  (project m n).comp ⟨Subtype.val, continuous_subtype_val⟩

private lemma respects (m n : ℕ) : FactorsThrough (raw m n) (axesPower m n) := fun a b h ↦
  Quotient.sound (s := axisSetoid m n) (Or.inr ⟨a.2, b.2, congrArg Subtype.val h⟩)

public def frame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) : C(axes, Space m n) :=
  (axesPower_quotient hm hn).lift (raw m n) (respects m n)

public theorem frame_project {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : axes) :
    frame hm hn (axesPower m n a) = project m n a.val :=
  DFunLike.congr_fun ((axesPower_quotient hm hn).lift_comp (raw m n) (respects m n)) a

public theorem readPowers_frame {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (a : axes) :
    readPowers m n (frame hm hn a) = a.val := by
  obtain ⟨b, rfl⟩ := (axesPower_quotient hm hn).surjective a
  rw [frame_project]; exact readPowers_project ..

public theorem frame_embedding {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsEmbedding (frame hm hn) := by
  apply IsEmbedding.of_comp (frame hm hn).continuous (readPowers m n).continuous
  have e : readPowers m n ∘ frame hm hn = Subtype.val := funext (readPowers_frame hm hn)
  rw [e]; exact IsEmbedding.subtypeVal

end AxisPowerTorus
end
