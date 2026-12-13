/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.ProjectiveHemisphere
public import MathlibExt.Topology.Sphere.SuspensionQuotient
import MathlibExt.Topology.Convenient.QuotientProduct
import Mathlib.Tactic

/-! # The projective hemisphere after deleting the south pole -/
noncomputable section
open Set Function Topology Metric AlgebraicTopology
open scoped LinearAlgebra.Projectivization unitInterval
namespace EquatorialAntipodes
local notation "S" d => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "P" d => ℙ ℝ (Fin (d + 1) → ℝ)

private lemma south_height (d) : height d (southPt d) = -1 := by
  simp [height_apply, southPt]
public theorem south_fiber (d : ℕ) (z : S d) : project d z = project d
    (southPt d) ↔ z = southPt d := by
  rw [project_eq]; refine ⟨fun h ↦ h.elim id ?_, Or.inl⟩
  rintro ⟨zero, eq⟩; have e := congrArg (height d) eq
  rw [south_height, height_apply] at e; change (-1 : ℝ) = -(z.val (Fin.last d)) at e
  rw [height_apply] at zero; linarith
public theorem south_closed (d : ℕ) : IsClosed ({project d (southPt d)} : Set (Space d)) := by
  apply (quotient_map d).isClosed_preimage.mp
  rw [show project d ⁻¹' {project d (southPt d)} = {southPt d} from Set.ext (south_fiber d)]
  exact isClosed_singleton
private def punct (d : ℕ) : Set (Space d) := {project d (southPt d)}ᶜ
private def cyl (n : ℕ) := (project (n + 1)).comp (sphereSuspensionQuotientMap n)
private def slice (n : ℕ) := (cyl n).restrictPreimage (punct (n + 1))
private lemma slQ (n : ℕ) : IsQuotientMap (slice n) :=
  ((quotient_map _).comp (sphereSuspensionQuotientMap_isQuotientMap n)).restrictPreimage_isOpen
    (south_closed _).isOpen_compl
private lemma level (n : ℕ) (x : S n) (t : I) :
    height (n + 1) (sphereSuspensionQuotientMap n (x, t)) = 2*t.val-1 := by
  rw [height_apply]; simp [sphereSuspensionQuotientMap, EuclideanSpace.finAddEquivProd,
    EuclideanSpace.sumEquivProd]
-- In suspension coordinates slide the lower open half to the equator, fixing
-- every upper latitude and hence also every identified equatorial pair.
private def half : I := ⟨1 / 2, by norm_num⟩
private def advance (s t : I) : I := Icc.convexComb t (max t half) s
private lemma fixed (s t : I) (h : 1 / 2 ≤ t.val) : advance s t = t := by
  rw [advance, max_eq_left (show half ≤ t from h), Icc.convexComb_eq]
private lemma grows (s t : I) : t ≤ advance s t := Icc.le_convexComb (le_max_left t half) s
private lemma ok (n) (x : S n) (t : I) : cyl n (x, t) ∈ punct (n + 1) ↔ t ≠ 0 := by
  apply not_congr; change project _ _ = _ ↔ _; rw [south_fiber]
  refine ⟨fun e ↦ ?_, fun e ↦ e ▸ sphereSuspensionQuotientMap_zero n x⟩
  have h := congrArg (height (n + 1)) e; rw [level, south_height] at h
  exact Subtype.ext (by change t.val = 0; linarith)
private def next (n) (s : I) (z : cyl n ⁻¹' punct (n + 1)) : cyl n ⁻¹' punct (n + 1) :=
  ⟨(z.val.1, advance s z.val.2), (ok ..).mpr (ne_of_gt (lt_of_lt_of_le
    (lt_of_le_of_ne (unitInterval.nonneg _) (Ne.symm ((ok ..).mp z.2))) (grows ..)))⟩
private def move (n) : C(I × ↥(cyl n ⁻¹' punct (n + 1)), punct (n + 1)) :=
  (slice n).comp ⟨fun p ↦ next n p.1 p.2, by
    apply Continuous.subtype_mk
    apply Continuous.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
    unfold advance Icc.convexComb; fun_prop⟩
private def clock (n) := (ContinuousMap.id I).prodMap (slice n)
private lemma clockQ (n) : IsQuotientMap (clock n) := (slQ n).prodMap_right
private lemma respects (n) : FactorsThrough (move n) (clock n) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ h; obtain rfl : u = v := congrArg Prod.fst h
  have e : cyl n a.val = cyl n b.val := congrArg (fun w : I × punct (n + 1) ↦ w.2.val) h
  have sameH := congrArg (quotientHeight (n + 1)) e
  change quotientHeight _ (project _ _) = quotientHeight _ (project _ _) at sameH
  rw [quotientHeight_project, quotientHeight_project, level, level] at sameH
  have eq : a.val.2 = b.val.2 := Subtype.ext (by linarith)
  by_cases hb : 1 / 2 ≤ a.val.2.val
  · have ff (x : cyl n ⁻¹' punct (n + 1)) (hx : 1 / 2 ≤ x.val.2.val) : next n u x = x :=
      Subtype.ext (Prod.ext rfl (fixed u _ hx))
    change slice n (next n u a) = slice n (next n u b)
    rw [ff a hb, ff b (eq ▸ hb)]; exact Subtype.ext e
  · have ea := (project_eq ..).mp e
    rcases ea with es | ⟨hl, _⟩
    · obtain ⟨_, h0 | h1 | hp⟩ := sphereSuspensionQuotientMap_eq n a.val b.val es
      · exact (((ok ..).mp a.2) h0).elim
      · have top : a.val.2.val = 1 := congrArg Subtype.val h1; exact (hb (by linarith)).elim
      · obtain rfl : a = b := Subtype.ext (Prod.ext hp eq); rfl
    · change height _ (sphereSuspensionQuotientMap n (a.val.1, a.val.2)) = 0 at hl
      rw [level] at hl; exact (hb (by linarith)).elim
private def motion (n) := (clockQ n).lift (move n) (respects n)
private lemma eval (n) (s : I) (v) : motion n (s, slice n v) = slice n (next n s v) :=
  DFunLike.congr_fun ((clockQ n).lift_comp _ (respects n)) (s, v)
private lemma hemi_pos (d) (p : P d) : 0 ≤ quotientHeight d (hemisphere d p) := by
  have h := mem_range_self (f := hemisphere d) p; rw [(projective_hemisphere d).2.2] at h; exact h
public def puncturedHemisphere (d) : C(P d, ↥({project d (southPt d)}ᶜ : Set (Space d))) :=
  ⟨fun p ↦ ⟨hemisphere d p, by
    intro eq; have h := hemi_pos d p; rw [eq, quotientHeight_project, south_height] at h; linarith⟩,
    (hemisphere d).continuous.subtype_mk _⟩
public theorem puncturedHemisphere_val (d) (p : P d) :
    (puncturedHemisphere d p).val = hemisphere d p := by unfold puncturedHemisphere; rfl

/-- **Deleting the south pole retracts the equatorial quotient onto its projective hemisphere.**
In a sphere of positive dimension with antipodal identification only on the equator, the
complement of the south pole strongly deformation retracts onto the upper hemisphere image.

Source: Derived for the quotient posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156. -/
public theorem punctured_retract (n : ℕ) :
    ∃ r : C(↥({project (n + 1) (southPt (n + 1))}ᶜ : Set (Space (n + 1))), P (n + 1)),
      LeftInverse r (puncturedHemisphere (n + 1)) ∧ Nonempty ((ContinuousMap.id _).HomotopyRel
        ((puncturedHemisphere (n + 1)).comp r) (range (puncturedHemisphere (n + 1)))) := by
  let d := n + 1
  have at_zero (z : punct d) : motion n (0, z) = z := by
    obtain ⟨x, rfl⟩ := (slQ n).surjective z; rw [eval]; apply congrArg (slice n); apply Subtype.ext
    refine Prod.ext rfl ?_; apply Subtype.ext; simp [next, advance]
  have upper (z : punct d) : 0 ≤ quotientHeight d (motion n (1, z)).val := by
    obtain ⟨x, rfl⟩ := (slQ n).surjective z; rw [eval]
    change 0 ≤ quotientHeight _ (project _ (sphereSuspensionQuotientMap n (_, advance 1 _)))
    rw [quotientHeight_project, level, advance, Icc.convexComb_one]
    have h : (1 / 2 : ℝ) ≤ (max x.val.2 half).val := (le_max_right x.val.2 half : half ≤ _)
    linarith
  have fixH (s : I) (z : punct d) (hz : 0 ≤ quotientHeight d z.val) : motion n (s, z) = z := by
    obtain ⟨x, rfl⟩ := (slQ n).surjective z; rw [eval]; apply congrArg (slice n); apply Subtype.ext
    refine Prod.ext rfl ?_; apply fixed
    change 0 ≤ quotientHeight _ (project _ (sphereSuspensionQuotientMap n (x.val.1, x.val.2))) at hz
    rw [quotientHeight_project, level] at hz; linarith
  let r : C(punct d, P d) := (forgetSide d).comp ⟨fun z ↦ (motion n (1, z)).val, by fun_prop⟩
  have left : LeftInverse r (puncturedHemisphere d) := by
    intro p; change forgetSide _ (motion n (1, puncturedHemisphere d p)).val = _
    exact (congrArg (fun z : punct d ↦ forgetSide d z.val)
      (fixH 1 (puncturedHemisphere d p) (hemi_pos d p))).trans ((projective_hemisphere d).2.1 p)
  refine ⟨r, left, ⟨⟨⟨motion n, at_zero, ?_⟩, ?_⟩⟩⟩
  · intro z; have u := upper z; change (motion n (1, z)).val ∈ {y | 0 ≤ quotientHeight d y} at u
    rw [← (projective_hemisphere d).2.2] at u; obtain ⟨p, h⟩ := u
    apply Subtype.ext
    change (motion n (1, z)).val = hemisphere d (forgetSide d (motion n (1, z)).val)
    rw [← h, (projective_hemisphere d).2.1 p]
  · rintro s _ ⟨p, rfl⟩; exact fixH s _ (hemi_pos d p)

end EquatorialAntipodes
end
