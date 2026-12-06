/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Logic.PositiveRelevant.Correspondence

/-!
# The strict chain `C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺`

The inclusions `C⁺ ⊆ T⁺ ⊆ E⁺ ⊆ R⁺` are `system_inclusions`. Each of them is strict: by soundness,
a formula that is refuted on a frame where the smaller calculus is sound is no theorem of it.

* A three-point frame in the structural class of C⁺ (`Frame.ForSystem`) fails the contraction
  condition `x · y ⊆ (x · y) · y`, so by `Frame.contract_iff` some instance of contraction is
  refuted on it.
* A two-point frame in the structural class of T⁺ refutes `((p → p) → q) → q`, an instance of the
  first E scheme.
* The two-point frame of `Frame.positiveE_without_rightNormal` validates every E⁺ theorem, but it
  has a point with no normal right witness, which validity of every instance of assertion would
  give through `Frame.assertion_iff`.

## Main results

* `proper_extensions`: `C⁺ ⊊ T⁺`, `T⁺ ⊊ E⁺` and `E⁺ ⊊ R⁺`.

Source: S. B. Knudstorp, *Undecidability in relevant logic*, J. Symbolic Logic (2026), 1–27,
numbering of [arXiv:2605.29880v2](https://arxiv.org/abs/2605.29880v2) (the version read): §2.2,
p. 5, the strict inclusions stated after Proposition 2.7. The three countermodels are derived here.
-/

public section

namespace MathlibExt.Logic.PositiveRelevant

-- When `e` is the only normal point and a left identity (`R e x y ↔ x = y`), `x ≤ y` iff `x = y`.
private theorem leftUnit_below {K : Type*} {r : K → K → K → Prop} {e : K}
    (he : ∀ x y, r e x y ↔ x = y) {x y : K} : (FrameData.mk r {e}).below x y ↔ x = y := by
  constructor
  · rintro ⟨n, hn, h⟩
    rw [Set.mem_singleton_iff] at hn
    rw [hn] at h
    exact (he x y).1 h
  · rintro rfl
    exact ⟨e, rfl, (he x x).2 rfl⟩

-- The frame of a ternary relation in which `e` acts as a left identity, with `N = {e}`.
private def leftUnitFrame {K : Type*} (r : K → K → K → Prop) (e : K)
    (he : ∀ x y, r e x y ↔ x = y) : Frame K where
  rel := r
  normal := {e}
  refl _ := (leftUnit_below he).2 rfl
  trans h k := (leftUnit_below he).2 (((leftUnit_below he).1 h).trans ((leftUnit_below he).1 k))
  normal_up hn h := (leftUnit_below he).1 h ▸ hn
  weaken hr hx hy hz := by
    obtain rfl := (leftUnit_below he).1 hx
    obtain rfl := (leftUnit_below he).1 hy
    obtain rfl := (leftUnit_below he).1 hz
    exact hr

private theorem leftUnitFrame_below {K : Type*} {r : K → K → K → Prop} {e : K}
    {he : ∀ x y, r e x y ↔ x = y} {x y : K} : (leftUnitFrame r e he).below x y ↔ x = y :=
  leftUnit_below he

/-! ### `C⁺ ⊊ T⁺` -/

-- On `Fin 3`, `0` is the normal left identity, `x · x = {x}` for every `x`, `1 · 0 = 1 · 2 = {2}`,
-- and `2 · 0 = 2 · 1 = ∅`. Contraction fails at `2 ∈ 1 · 0`, as `(1 · 0) · 0 = 2 · 0 = ∅`.
private def cRel (x y z : Fin 3) : Bool :=
  (x == 0 && y == z) || (x == y && y == z) || (x == 1 && y != 1 && z == 2)

private def cFrame : Frame (Fin 3) :=
  leftUnitFrame (fun x y z => cRel x y z) 0 (by decide)

private theorem cFrame_forSystem : cFrame.ForSystem .c where
  syll := by
    have h : ∀ x y z, cRel x y z → ∃ u, cRel x y u ∧ cRel x u z := by decide
    exact fun x y z => h x y z
  prefixing := by
    have h : ∀ x y u z w, cRel x y u → cRel u z w → ∃ v, cRel y z v ∧ cRel x v w := by decide
    exact fun x y u z w => h x y u z w
  suffix := by
    have h : ∀ x y u z w, cRel x y u → cRel u z w → ∃ v, cRel x z v ∧ cRel y v w := by decide
    exact fun x y u z w => h x y u z w
  pseudoMP _ := by
    have h : ∀ x, cRel x x x := by decide
    exact h
  contract h := by simp [System.includes] at h
  rightNormal h := by simp [System.includes] at h
  exchange h := by simp [System.includes] at h

private theorem cFrame_not_contract : ¬ cFrame.Condition .contract := by
  intro h
  have hno : ¬ ∃ u, cRel 1 0 u ∧ cRel u 0 2 := by decide
  exact hno (h (x := 1) (y := 0) (z := 2) rfl)

/-! ### `T⁺ ⊊ E⁺` -/

-- On `Bool`, `false` is the normal left identity, `true · false = {false}` and
-- `true · true = {false, true}`.
private def tRel (x y z : Bool) : Bool := if x then y || !z else y == z

private def tFrame : Frame Bool :=
  leftUnitFrame (fun x y z => tRel x y z) false (by decide)

private theorem tFrame_forSystem : tFrame.ForSystem .t where
  syll := by
    have h : ∀ x y z, tRel x y z → ∃ u, tRel x y u ∧ tRel x u z := by decide
    exact fun x y z => h x y z
  prefixing := by
    have h : ∀ x y u z w, tRel x y u → tRel u z w → ∃ v, tRel y z v ∧ tRel x v w := by decide
    exact fun x y u z w => h x y u z w
  suffix := by
    have h : ∀ x y u z w, tRel x y u → tRel u z w → ∃ v, tRel x z v ∧ tRel y v w := by decide
    exact fun x y u z w => h x y u z w
  pseudoMP _ := by
    have h : ∀ x, tRel x x x := by decide
    exact h
  contract _ := by
    have h : ∀ x y z, tRel x y z → ∃ u, tRel x y u ∧ tRel u y z := by decide
    exact fun x y z => h x y z
  rightNormal h := by simp [System.includes] at h
  exchange h := by simp [System.includes] at h

-- `p` holds exactly at `true` and `q` exactly at `false`.
private def tVal : tFrame.Valuation where
  atAtom i := {x | x = (i == 0)}
  up _ := fun hx h => leftUnitFrame_below.1 h ▸ hx

-- At `true`, `(p → p) → q` holds but `q` fails.
private theorem tFrame_not_valid_elimE :
    ¬ tFrame.Valid (Scheme.elimE.form (.atom 0) (.atom 1) (.atom 0)) := by
  intro hv
  have hsat : tFrame.Sat tVal (.imp (.imp (.atom 0) (.atom 0)) (.atom 1)) true := by
    change ∀ y z : Bool, tRel true y z = true →
      (∀ u v : Bool, tRel y u v = true → u = (0 == 0) → v = (0 == 0)) → z = (1 == 0)
    decide
  have hq : tFrame.Sat tVal (.atom 1) true := (tFrame.valid_imp_iff _ _).1 hv tVal true hsat
  exact Bool.noConfusion (show true = false from hq)

/-- **Positive relevant calculi: the strict chain C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺.** The theorem sets satisfy
the strict chain `C⁺ ⊊ T⁺ ⊊ E⁺ ⊊ R⁺`: at each of the three steps every theorem of the smaller
calculus belongs to the larger, and at least one formula of the larger calculus does not belong to
the smaller.

The inclusions are `system_inclusions`. Each strictness comes from a frame on which the smaller
calculus is sound: a three-point frame in the structural class of C⁺ on which the contraction
condition `x · y ⊆ (x · y) · y` fails, so that by `Frame.contract_iff` some instance of
contraction is no C⁺ theorem; a two-point frame in the structural class of T⁺ refuting
`((p → p) → q) → q`; and the frame of `Frame.positiveE_without_rightNormal`, which validates every
E⁺ theorem but not every instance of assertion.

Source: S. B. Knudstorp, *Undecidability in relevant logic*, J. Symbolic Logic (2026), 1–27,
numbering of arXiv:2605.29880v2 (the version read): §2.2, p. 5, the strict inclusions stated
after Proposition 2.7. The countermodels are derived here. -/
theorem proper_extensions : System.c.logic ⊂ System.t.logic ∧
    System.t.logic ⊂ System.e.logic ∧ System.e.logic ⊂ System.r.logic := by
  obtain ⟨-, hct, hte, her⟩ := system_inclusions
  refine ⟨⟨hct, fun h => cFrame_not_contract (cFrame.contract_iff.1 fun a b c => ?_)⟩,
    ⟨hte, fun h => tFrame_not_valid_elimE (tFrame.sound tFrame_forSystem (h ?_))⟩,
    ⟨her, fun h => ?_⟩⟩
  · exact cFrame.sound cFrame_forSystem (h (Derives.ax .contract (Or.inl rfl) a b c))
  · exact Derives.ax .elimE (Or.inl rfl) _ _ _
  · obtain ⟨F, hE, hno⟩ := Frame.positiveE_without_rightNormal
    obtain ⟨n, hn, hr⟩ := F.refl true
    exact hno ⟨n, hn, F.assertion_iff.1 (fun a b c => hE _ (h (.ax .assertion rfl a b c))) hr⟩

end MathlibExt.Logic.PositiveRelevant
