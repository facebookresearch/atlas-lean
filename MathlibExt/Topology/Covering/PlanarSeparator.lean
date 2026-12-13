/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import Mathlib.Analysis.Normed.Module.Normalize
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Algebra.Projectivization
public import Mathlib.Analysis.Normed.Module.Ball.Action
import MathlibExt.Topology.Homotopy.BorsukUlam
import Mathlib.Tactic

/-! # Planar separators of a double covering

The direction of the difference between the two observed points changes sign under sheet
exchange. Its square is a circle map on the base, called the unit discriminant.
-/

public section
noncomputable section
open Set Function Topology NormedSpace
open scoped unitInterval

namespace DoubleCoverSeparator

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
local notation "T" => UnitAddCircle
local notation "halfTurn" => ((1/2:ℝ):UnitAddCircle)

private def mate {A : Type*} (h : Nat.card A = 2) (a : A) : A :=
  ((Nat.card_eq_two_iff' a).mp h).exists.choose

private lemma mate_ne {A : Type*} (h : Nat.card A = 2) (a : A) : mate h a ≠ a :=
  ((Nat.card_eq_two_iff' a).mp h).exists.choose_spec

private lemma mate_unique {A : Type*} (h : Nat.card A = 2) (a v : A) (hv : v ≠ a) :
    mate h a = v :=
  ((Nat.card_eq_two_iff' a).mp h).unique (mate_ne h a) hv

omit [TopologicalSpace E] [TopologicalSpace B] in
private lemma onto (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) : Surjective p := by
  intro b
  obtain ⟨u, _, _, _⟩ := Nat.card_eq_two_iff.mp (hc b); exact ⟨u.val, u.property⟩

def other (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (e : E) : E :=
  (mate (hc (p e)) ⟨e, rfl⟩).val

omit [TopologicalSpace E] [TopologicalSpace B] in
lemma other_proj (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (e : E) : p (other hc e) = p e :=
  (mate (hc (p e)) ⟨e, rfl⟩).property

omit [TopologicalSpace E] [TopologicalSpace B] in
lemma other_ne (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (e : E) : other hc e ≠ e := fun h ↦
  mate_ne _ _ (Subtype.ext h)

omit [TopologicalSpace E] [TopologicalSpace B] in
lemma other_eq (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) {e y : E} (hy : p y = p e)
    (hne : y ≠ e) : other hc e = y :=
  congrArg Subtype.val
    (mate_unique (hc (p e)) ⟨e, rfl⟩ ⟨y, hy⟩ (fun h ↦ hne (congrArg Subtype.val h)))

omit [TopologicalSpace E] [TopologicalSpace B] in
lemma other_twice (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (e : E) :
    other hc (other hc e) = e :=
  other_eq hc (other_proj hc e).symm (other_ne hc e).symm

private lemma continuous_other (hp : IsCoveringMap p)
    (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) : Continuous (other hc) := by
  rw [continuous_iff_continuousAt]; intro e
  obtain ⟨disc, U, he, _, ho, H, pr⟩ := hp (p e)
  let S (z : p ⁻¹' U) : U × (p ⁻¹' {p e}) := ((H z).1, mate (hc (p e)) (H z).2)
  have hS : Continuous S :=
    (continuous_fst.comp H.continuous).prodMk
      ((continuous_of_discreteTopology : Continuous (mate (hc (p e)))).comp
        (continuous_snd.comp H.continuous))
  have eq (z : p ⁻¹' U) : other hc z.val = (H.symm (S z)).val := by
    apply other_eq hc
    · rw [← pr, H.apply_symm_apply]; exact pr z
    · intro eid
      have h := congrArg (fun w : p ⁻¹' U ↦ (H w).2) (Subtype.ext eid : H.symm (S z) = z)
      simp only [H.apply_symm_apply] at h; exact mate_ne (hc (p e)) (H z).2 h
  apply (ho.continuousOn_iff.mp _ he); apply continuousOn_iff_continuous_domRestrict.mpr
  exact
    (continuous_subtype_val.comp (H.symm.continuous.comp hS)).congr (fun z ↦ (eq z).symm)

def exchange (hp : IsCoveringMap p) (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) : E ≃ₜ E where
  toFun := other hc
  invFun := other hc
  left_inv := other_twice hc
  right_inv := other_twice hc
  continuous_toFun := continuous_other hp hc
  continuous_invFun := continuous_other hp hc

private theorem oq (hp : IsCoveringMap p) (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) :
    IsOpenQuotientMap p :=
  ⟨onto hc, hp.continuous, hp.isOpenMap⟩

omit [TopologicalSpace E] [TopologicalSpace B] in
private lemma invariant_factors {X : Type*} (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2)
    (f : E → X) (h : ∀ e, f (other hc e) = f e) : FactorsThrough f p := by
  intro x y hy
  by_cases e : x = y
  · exact congrArg f e
  · exact (h x).symm.trans (congrArg f (other_eq hc hy.symm (Ne.symm e)))

private def down {X : Type*} [TopologicalSpace X] (hp : IsCoveringMap p)
    (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (f : C(E, X)) (h : ∀ e, f (other hc e) = f e) :
    C(B, X) :=
  let q : C(E, B) := ⟨p, hp.continuous⟩
  let hf : FactorsThrough f q := invariant_factors hc f h
  (show IsQuotientMap q from (oq hp hc).isQuotientMap).lift f hf

private lemma down_val {X : Type*} [TopologicalSpace X] (hp : IsCoveringMap p)
    (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (f : C(E, X)) (h : ∀ e, f (other hc e) = f e)
    (e : E) : down hp hc f h (p e) = f e := by
  unfold down
  exact
    DFunLike.congr_fun
      ((show IsQuotientMap (⟨p, hp.continuous⟩ : C(E, B)) from
            (oq hp hc).isQuotientMap).lift_comp
        f (invariant_factors hc f h))
      e

abbrev Separates (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (f : E → ℂ) : Prop :=
  ∀ e, f e ≠ f (other hc e)

abbrev OddPhase (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2) (u : E → T) : Prop :=
  ∀ e, u (other hc e) = u e + halfTurn

private abbrev angle :=
  AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)

private lemma half_image : angle halfTurn = -1 := by
  apply Subtype.ext; rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  change (Circle.exp (2 * Real.pi / 1 * (1 / 2)) : ℂ) = -1
  rw [show 2 * Real.pi / 1 * (1 / 2) = Real.pi by ring]; exact Complex.exp_pi_mul_I

private lemma shift_image (x : T) : angle (x + halfTurn) = -angle x := by
  simp only [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add]
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero halfTurn, half_image]; simp

private lemma half_twice : halfTurn + halfTurn = 0 := by
  rw [← AddCircle.coe_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
  exact AddCircle.coe_period 1

private lemma half_ne : halfTurn ≠ 0 := by
  intro e; have h := half_image
  rw [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_zero] at h
  have z := congrArg (fun x : Circle ↦ (x : ℂ)) h; norm_num at z

private def ray (v : { z : ℂ // z ≠ 0 }) : Circle :=
  ⟨NormedSpace.normalize v.val, mem_sphere_zero_iff_norm.mpr (norm_normalize v.property)⟩

private lemma continuous_ray : Continuous ray :=
  ((continuous_subtype_val.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr z.property).smul
        continuous_subtype_val).subtype_mk
    _

variable (hp : IsCoveringMap p) (hc : ∀ b, Nat.card (p ⁻¹' {b}) = 2)
def phase (f : C(E, ℂ)) (h : Separates hc f) : C(E, T) where
  toFun e := angle.symm (ray ⟨f e - f (other hc e), sub_ne_zero.mpr (h e)⟩)
  continuous_toFun :=
    angle.symm.continuous.comp
      (continuous_ray.comp
        ((f.continuous.sub (f.continuous.comp (continuous_other hp hc))).subtype_mk _))

lemma phase_odd (f : C(E, ℂ)) (h : Separates hc f) : OddPhase hc (phase hp hc f h) := by
  intro e; apply angle.injective; rw [shift_image]; apply Subtype.ext
  change ((angle (angle.symm _)) : ℂ) = -((angle (angle.symm _)) : ℂ)
  rw [angle.apply_symm_apply, angle.apply_symm_apply]
  change
    NormedSpace.normalize (f (other hc e) - f (other hc (other hc e))) =
      -NormedSpace.normalize (f e - f (other hc e))
  rw [other_twice, ← normalize_neg, neg_sub]

def planar (u : C(E, T)) : C(E, ℂ) :=
  ⟨fun e ↦ (angle (u e) : ℂ),
    continuous_subtype_val.comp (angle.continuous.comp u.continuous)⟩

lemma planar_apply (u : C(E, T)) (e : E) : planar u e = ((u e).toCircle : ℂ) :=
  congrArg Subtype.val (AddCircle.homeomorphCircle_apply one_ne_zero _)

omit [TopologicalSpace B] in
lemma planar_neg (u : C(E, T)) (h : OddPhase hc u) (e : E) :
    planar u (other hc e) = -planar u e := by
  change (angle (u (other hc e)) : ℂ) = -(angle (u e) : ℂ); rw [h, shift_image]; rfl

omit [TopologicalSpace B] in
lemma planar_sep (u : C(E, T)) (h : OddPhase hc u) : Separates hc (planar u) := by
  intro e eq; rw [planar_neg hc u h] at eq
  exact (angle (u e)).coe_ne_zero (by change planar u e = 0; linear_combination eq / 2)

lemma phase_planar (u : C(E, T)) (h : OddPhase hc u) :
    phase hp hc (planar u) (planar_sep hc u h) = u := by
  ext e; apply angle.injective; change angle (angle.symm _) = _
  rw [angle.apply_symm_apply]; apply Subtype.ext
  change NormedSpace.normalize (planar u e - planar u (other hc e)) = planar u e
  rw [planar_neg hc u h, sub_neg_eq_add, ← two_smul ℝ, normalize_smul]
  simp only [show SignType.sign (2 : ℝ) = 1 from sign_pos (by norm_num)]
  simpa [planar] using normalize_eq_self_of_norm_eq_one (Circle.norm_coe (angle (u e)))

lemma translate_separates (f : C(E, ℂ)) (hf : Separates hc f) (a : C(B, ℂ)) :
    Separates hc (f + a.comp ⟨p, hp.continuous⟩ : C(E, ℂ)) := by
  intro e eq; apply hf e; change f e + a (p e) = f (other hc e) + a (p (other hc e)) at eq
  rw [other_proj hc e] at eq; exact add_right_cancel eq

lemma translated_phase (f : C(E, ℂ)) (hf : Separates hc f) (a : C(B, ℂ)) :
    phase hp hc (f + a.comp ⟨p, hp.continuous⟩) (translate_separates hp hc f hf a) =
      phase hp hc f hf := by
  ext e; apply angle.injective; change angle (angle.symm _) = angle (angle.symm _)
  rw [angle.apply_symm_apply, angle.apply_symm_apply]
  apply Subtype.ext
  change
    NormedSpace.normalize ((f e + a (p e)) - (f (other hc e) + a (p (other hc e)))) =
      NormedSpace.normalize _
  rw [other_proj hc e, add_sub_add_right_eq_sub]

/-! ## The downstairs discriminant and the root cover -/

local notation "doubleMap" => (2 • · : T → T)
local notation "powerCover" =>
  IsAddQuotientCoveringMap.isCoveringMap _ _
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2)
private def doubled {X : Type*} [TopologicalSpace X] (u : C(X, T)) : C(X, T) :=
  2 • u

private lemma ker_two {v : T} (h : doubleMap v = 0) : v = 0 ∨ v = halfTurn := by
  obtain ⟨j, hj, eq⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp h
  interval_cases j <;> simp_all

private lemma same_double {v w : T} (h : doubleMap v = doubleMap w) :
    v = w ∨ v = w + halfTurn := by
  have eq : doubleMap (v - w) = 0 := by
    change 2 • (v - w) = 0; rw [nsmul_sub]
    exact sub_eq_zero.mpr h
  rcases ker_two eq with h | h
  · exact Or.inl (sub_eq_zero.mp h)
  · right; rw [← h]; abel

private lemma twice_shift (x : T) : doubleMap (x + halfTurn) = doubleMap x := by
  change 2 • (x + halfTurn) = _; rw [nsmul_add, two_nsmul halfTurn, half_twice, add_zero]

private lemma shifted_ne (x : T) : x + halfTurn ≠ x := fun h ↦ half_ne ((add_eq_left).mp h)

omit [TopologicalSpace B] in
private lemma phase_inv (u : C(E, T)) (hu : OddPhase hc u) (e : E) :
    doubled u (other hc e) = doubled u e := by
  change doubleMap (u (other hc e)) = doubleMap (u e); rw [hu, twice_shift]

def discriminant (f : C(E, ℂ)) (hf : Separates hc f) : C(B, T) :=
  down hp hc (doubled (phase hp hc f hf)) (phase_inv hc _ (phase_odd hp hc f hf))

lemma disc_at (f : C(E, ℂ)) (hf : Separates hc f) (e : E) :
    discriminant hp hc f hf (p e) = 2 • phase hp hc f hf e :=
  down_val ..

omit [TopologicalSpace B] in
private lemma sub_inv (u v : C(E, T)) (hu : OddPhase hc u) (hv : OddPhase hc v) (e : E) :
    (v - u) (other hc e) = (v - u) e := by
  change v (other hc e) - u (other hc e) = _
  rw [hu, hv]; change _ = v e - u e; abel

def ratio (f g : C(E, ℂ)) (hf : Separates hc f) (hg : Separates hc g) : C(B, T) :=
  down hp hc (phase hp hc g hg - phase hp hc f hf)
    (sub_inv hc _ _ (phase_odd hp hc f hf) (phase_odd hp hc g hg))

lemma ratio_at (f g : C(E, ℂ)) (hf : Separates hc f) (hg : Separates hc g) (e : E) :
    ratio hp hc f g hf hg (p e) = phase hp hc g hg e - phase hp hc f hf e :=
  down_val ..

lemma disc_sub (f g : C(E, ℂ)) (hf : Separates hc f) (hg : Separates hc g) :
    discriminant hp hc g hg - discriminant hp hc f hf = 2 • ratio hp hc f g hf hg := by
  ext b; obtain ⟨e, rfl⟩ := onto hc b
  change
    discriminant hp hc g hg (p e) - discriminant hp hc f hf (p e) =
      2 • ratio hp hc f g hf hg (p e)
  rw [disc_at, disc_at, ratio_at, nsmul_sub]

private lemma shifted_odd (u : C(E, T)) (hu : OddPhase hc u) (h : C(B, T)) :
    OddPhase hc (u + h.comp ⟨p, hp.continuous⟩) := by
  intro e
  change u (other hc e) + h (p (other hc e)) = u e + h (p e) + halfTurn
  rw [hu, other_proj hc e]; abel

def twist (f : C(E, ℂ)) (hf : Separates hc f) (h : C(B, T)) : C(E, ℂ) :=
  planar (phase hp hc f hf + h.comp ⟨p, hp.continuous⟩)

lemma twist_sep (f : C(E, ℂ)) (hf : Separates hc f) (h : C(B, T)) :
    Separates hc (twist hp hc f hf h) :=
  planar_sep hc _ (shifted_odd hp hc _ (phase_odd hp hc f hf) h)

lemma twist_phase (f : C(E, ℂ)) (hf : Separates hc f) (h : C(B, T)) :
    phase hp hc (twist hp hc f hf h) (twist_sep hp hc f hf h) =
      phase hp hc f hf + h.comp ⟨p, hp.continuous⟩ :=
  phase_planar hp hc _ (shifted_odd hp hc _ (phase_odd hp hc f hf) h)

/-- **Two planar separator phases on a double cover differ by a unique downstairs phase.**

Let $p:E\to B$ be a two-sheeted covering and let $f,g:E\to\mathbb C$ be continuous
observations that distinguish the two points in every fibre. Write $u_f(e)\in T=\mathbb
R/\mathbb Z$ for the unit direction of $f(e)-f(\tau e)$ in angular coordinates, with $\tau e$
the other sheet, and define $u_g$ likewise. There is exactly one continuous $h:B\to T$ for
which $u_g(e)=u_f(e)+h(p(e))$ at every point of $E$. No basepoint or choice of a first sheet
is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
lemma ratio_unique (f g : C(E, ℂ)) (hf : Separates hc f) (hg : Separates hc g) :
    ∃! h : C(B, T), phase hp hc g hg = phase hp hc f hf + h.comp ⟨p, hp.continuous⟩ := by
  refine ⟨ratio hp hc f g hf hg, ?_, ?_⟩
  · ext e; change _ = phase hp hc f hf e + ratio hp hc f g hf hg (p e); rw [ratio_at]; abel
  · intro v hv; ext b; obtain ⟨e, rfl⟩ := onto hc b; rw [ratio_at]
    have h := DFunLike.congr_fun hv e
    change phase hp hc g hg e = phase hp hc f hf e + v (p e) at h; rw [h]; abel

lemma disc_twist (f : C(E, ℂ)) (hf : Separates hc f) (h : C(B, T)) :
    discriminant hp hc (twist hp hc f hf h) (twist_sep hp hc f hf h) =
      discriminant hp hc f hf + 2 • h := by
  ext b; obtain ⟨e, rfl⟩ := onto hc b; rw [disc_at, twist_phase]
  change 2 • (phase hp hc f hf e + h (p e)) = discriminant hp hc f hf (p e) + 2 • h (p e)
  rw [nsmul_add, disc_at]

namespace Roots
variable (d : C(B, T))
local notation "Root" => Function.Pullback (d : B → T) doubleMap
private def graph : { z : B × T // d z.1 = z.2 } ≃ₜ B where
  toFun z := z.val.1
  invFun b := ⟨(b, d b), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk d.continuous).subtype_mk _

private lemma cov : IsCoveringMap (Function.Pullback.fst : Root → B) :=
  (((Homeomorph.refl B).isCoveringMap.prodMap powerCover).restrictPreimage
        {z | d z.1 = z.2}).homeomorph_comp
    (graph d)

end Roots

local notation:max "RootOf" d:arg => Function.Pullback (DFunLike.coe d) doubleMap
private def toRoot (f : C(E, ℂ)) (hf : Separates hc f) :
    C(E, RootOf(discriminant hp hc f hf)) :=
  ⟨fun e ↦ ⟨(p e, phase hp hc f hf e), disc_at hp hc f hf e⟩,
    (hp.continuous.prodMk (phase hp hc f hf).continuous).subtype_mk _⟩

private lemma roots_bij (f : C(E, ℂ)) (hf : Separates hc f) :
    Bijective (toRoot hp hc f hf) := by
  let u := phase hp hc f hf; constructor
  · intro x y eq; have e : p x = p y := congrArg Function.Pullback.fst eq
    have h : u x = u y := congrArg Function.Pullback.snd eq
    by_contra ne; have hy := other_eq hc e.symm (Ne.symm ne)
    have ho := phase_odd hp hc f hf x
    change u (other hc x) = u x + halfTurn at ho; rw [hy, ← h] at ho
    exact shifted_ne _ ho.symm
  · intro z; obtain ⟨e, he⟩ := onto hc z.fst
    have h : doubleMap z.snd = doubleMap (u e) :=
      z.property.symm.trans
        ((congrArg (discriminant hp hc f hf) he.symm).trans (disc_at hp hc f hf e))
    rcases same_double h with h | h
    · exact ⟨e, Subtype.ext (Prod.ext he h.symm)⟩
    · exact
        ⟨other hc e,
          Subtype.ext
            (Prod.ext ((other_proj hc e).trans he) ((phase_odd hp hc f hf e).trans h.symm))⟩

def rootHomeomorph (f : C(E, ℂ)) (hf : Separates hc f) :
    E ≃ₜ RootOf(discriminant hp hc f hf) :=
  let d := discriminant hp hc f hf
  let r := toRoot hp hc f hf
  let loc : IsLocalHomeomorph (Function.Pullback.fst ∘ r) := hp.isLocalHomeomorph
  (loc.of_comp (Roots.cov d).isLocalHomeomorph r.continuous).toHomeomorphOfBijective
    (roots_bij hp hc f hf)

lemma root_at (f : C(E, ℂ)) (hf : Separates hc f) (e : E) :
    (rootHomeomorph hp hc f hf e).val = (p e, phase hp hc f hf e) := by rfl

private def readRoot (d : C(B, T)) (H : E ≃ₜ RootOf d) : C(E, T) :=
  ⟨Function.Pullback.snd ∘ H,
    (continuous_snd.comp continuous_subtype_val).comp H.continuous⟩

private lemma read_odd (d : C(B, T)) (H : E ≃ₜ RootOf d) (hbase : ∀ e, (H e).fst = p e) :
    OddPhase hc (readRoot d H) := by
  intro e; let y := other hc e
  have pr : (H y).fst = (H e).fst :=
    (hbase y).trans ((other_proj hc e).trans (hbase e).symm)
  have h : doubleMap (H y).snd = doubleMap (H e).snd :=
    (H y).property.symm.trans ((congrArg d pr).trans (H e).property)
  rcases same_double h with h | h
  · exact False.elim (other_ne hc e (H.injective (Subtype.ext (Prod.ext pr h))))
  · exact h

/-- **Planar separation with a prescribed discriminant is equivalent to a square pullback.**

Let $p:E\to B$ be a covering with exactly two points in every fibre and let $d:B\to T=\mathbb
R/\mathbb Z$ be continuous. There is a continuous observation $f:E\to\mathbb C$ separating
every fibre and having unit discriminant exactly $d$ if and only if $E$ is homeomorphic over
$B$ to $\{(b,u)\in B\times T:2u=d(b)\}$. The unit discriminant in complex coordinates is the
square of the unit direction from the other observed point to the chosen one. The
homeomorphism is required to preserve the projection, not just the total space.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
theorem realization (d : C(B, T)) :
    (∃ (f : C(E, ℂ)) (hf : Separates hc f), discriminant hp hc f hf = d) ↔
      ∃ H : E ≃ₜ RootOf d, ∀ e, (H e).fst = p e := by
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨rootHomeomorph hp hc f hf, fun _ ↦ rfl⟩
  · rintro ⟨H, hbase⟩; let u := readRoot d H; have hu := read_odd hc d H hbase
    refine ⟨planar u, planar_sep hc u hu, ?_⟩
    ext b; obtain ⟨e, rfl⟩ := onto hc b; rw [disc_at, phase_planar hp hc u hu]
    exact (H e).property.symm.trans (congrArg d (hbase e))

/-! ## Homotopies through separating maps -/

lemma unit_direction (f : C(E, ℂ)) (hf : Separates hc f) (e : E) :
    planar (phase hp hc f hf) e = NormedSpace.normalize (f e - f (other hc e)) := by
  change (angle (angle.symm _) : ℂ) = _; rw [angle.apply_symm_apply]; rfl

/-- **The unit discriminant of a planar separator is its squared difference direction.**

Let $p:E\to B$ be a two-sheeted covering, with $\tau$ exchanging the points in each fibre.
Suppose $f:E\to\mathbb C$ is continuous and $f(e)\ne f(\tau e)$ for every $e$. The unit
discriminant is a continuous map $d_f:B\to\mathbb R/\mathbb Z$. In complex unit-circle
coordinates its value at $p(e)$ is $((f(e)-f(\tau e))/|f(e)-f(\tau e)|)^2$. There is no
requirement that $f(e)$ itself be nonzero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
lemma disc_direction (f : C(E, ℂ)) (hf : Separates hc f) (e : E) :
    ((discriminant hp hc f hf (p e)).toCircle : ℂ) =
      (NormedSpace.normalize (f e - f (other hc e))) ^ 2 := by
  rw [disc_at, AddCircle.toCircle_nsmul, ← unit_direction hp hc f hf e, planar_apply]
  rfl

def straighten (f : C(E, ℂ)) (hf : Separates hc f) :
    f.HomotopyWith (planar (phase hp hc f hf)) (fun v ↦ Separates hc v) := by
  let u := phase hp hc f hf; let g := planar u
  refine
    { toFun := fun (z : unitInterval × E) ↦ (1 - (z.1 : ℝ)) • f z.2 + (z.1 : ℝ) • g z.2,
      continuous_toFun :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
              (f.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (g.continuous.comp continuous_snd)),
      map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
  · intro e; change (1 - (0 : ℝ)) • f e + (0 : ℝ) • g e = f e; simp
  · intro e; change (1 - (1 : ℝ)) • f e + (1 : ℝ) • g e = g e; simp
  · intro t e h
    change
      (1 - (t : ℝ)) • f e + (t : ℝ) • g e =
        (1 - (t : ℝ)) • f (other hc e) + (t : ℝ) • g (other hc e) at h
    let v := f e - f (other hc e); have nz : v ≠ 0 := sub_ne_zero.mpr (hf e)
    have hd : ‖v‖ • g e = v :=
      (congrArg (‖v‖ • ·) (unit_direction hp hc f hf e)).trans (norm_smul_normalize v)
    have hpos : 0 < (1 - (t : ℝ)) * ‖v‖ + ((t : ℝ) + (t : ℝ)) := by
      by_cases ht : (t : ℝ) = 0
      · simpa [ht] using norm_pos_iff.mpr nz
      · exact
          add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg _))
            (add_pos (lt_of_le_of_ne t.property.1 (Ne.symm ht))
              (lt_of_le_of_ne t.property.1 (Ne.symm ht)))
    have hn : ((1 - (t : ℝ)) * ‖v‖ + ((t : ℝ) + (t : ℝ))) • g e = 0 := by
      rw [add_smul, mul_smul, hd, add_smul]
      change (1 - (t : ℝ)) • (f e - f (other hc e)) + (_ + _) = 0
      rw [smul_sub]
      rw [show g (other hc e) = -g e from planar_neg hc u (phase_odd hp hc f hf) e,
        smul_neg] at h
      abel_nf at h ⊢; linear_combination h
    exact (smul_ne_zero hpos.ne' (angle (u e)).coe_ne_zero) hn

private lemma disc_deforms {f g : C(E, ℂ)} (hf : Separates hc f) (hg : Separates hc g)
    (H : f.HomotopyWith g (fun v ↦ Separates hc v)) :
    (discriminant hp hc f hf).Homotopic (discriminant hp hc g hg) := by
  let D (z : unitInterval × B) := discriminant hp hc (H.curry z.1) (H.prop z.1) z.2
  have cont : Continuous D := by
    apply (IsOpenQuotientMap.id.prodMap (oq hp hc)).isQuotientMap.continuous_iff.mpr
    let v (z : unitInterval × E) := H z - H (z.1, other hc z.2)
    have cv : Continuous v :=
      H.continuous.sub
        (H.continuous.comp
          (continuous_fst.prodMk ((continuous_other hp hc).comp continuous_snd)))
    have n (z : unitInterval × E) : v z ≠ 0 := sub_ne_zero.mpr (H.prop z.1 z.2)
    let a : C(unitInterval × E, T) :=
      ⟨fun z ↦ angle.symm (ray ⟨v z, n z⟩),
        angle.symm.continuous.comp (continuous_ray.comp (cv.subtype_mk _))⟩
    exact
      (doubled a).continuous.congr
        (fun z ↦ (disc_at hp hc (H.curry z.1) (H.prop z.1) z.2).symm)
  refine ⟨{ toFun := D, continuous_toFun := cont, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro b; have h : H.curry 0 = f := ContinuousMap.ext H.apply_zero
    change discriminant hp hc (H.curry 0) _ b = _; congr
  · intro b; have h : H.curry 1 = g := ContinuousMap.ext H.apply_one
    change discriminant hp hc (H.curry 1) _ b = _; congr

private lemma ker_norm (v : T) (h : doubleMap v = 0) : ((‖v‖ : ℝ) : T) = v := by
  rcases ker_two h with h | h
  · rw [h]; simp
  · rw [h,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
        (by norm_num : |(1 / 2 : ℝ)| ≤ |(1 : ℝ)| / 2),
      abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]

private lemma halve_null {X : Type*} [TopologicalSpace X] (r : C(X, T))
    (H : (0 : C(X, T)).Homotopy (2 • r)) : (0 : C(X, T)).Homotopic r := by
  let z : C(X, T) := 0; let sq := powerCover
  have h₀ (x : X) : H (0, x) = doubleMap (z x) := by rw [H.apply_zero]; simp [z]
  let L := sq.liftHomotopy H.toContinuousMap z h₀
  let k : C(X, T) := (L.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))) - r
  have ker (x : X) : doubleMap (k x) = 0 := by
    change 2 • (L (1, x) - r x) = 0; rw [nsmul_sub]; apply sub_eq_zero.mpr
    exact
      (congrFun (sq.liftHomotopy_lifts H.toContinuousMap z h₀) (1, x)).trans (H.apply_one x)
  let V : C(unitInterval × X, ℝ) :=
    ⟨fun z ↦ (z.1 : ℝ) * ‖k z.2‖,
      (continuous_subtype_val.comp continuous_fst).mul
        (k.continuous.norm.comp continuous_snd)⟩
  let mod1 : C(ℝ, T) := ⟨(↑), AddCircle.continuous_mk' 1⟩
  refine ⟨{ toContinuousMap := L - mod1.comp V, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x; change L (0, x) - ((0 * ‖k x‖ : ℝ) : T) = 0; rw [sq.liftHomotopy_zero]
    simp [z]
  · intro x; change L (1, x) - ((1 * ‖k x‖ : ℝ) : T) = r x
    rw [one_mul, ker_norm (k x) (ker x)]; change L (1, x) - (L (1, x) - r x) = r x; abel

private lemma ratio_null_of_disc {f g : C(E, ℂ)} (hf : Separates hc f) (hg : Separates hc g)
    (H : (discriminant hp hc f hf).Homotopy (discriminant hp hc g hg)) :
    (0 : C(B, T)).Homotopic (ratio hp hc f g hf hg) := by
  let a := discriminant hp hc f hf; let b := discriminant hp hc g hg
  let r := ratio hp hc f g hf hg
  apply halve_null r
  refine
    { toContinuousMap := H.toContinuousMap - a.comp ContinuousMap.snd, map_zero_left := ?_,
      map_one_left := ?_ }
  · intro x; change H (0, x) - a x = 0; rw [H.apply_zero]; exact sub_self _
  · intro x; change H (1, x) - a x = 2 • r x; rw [H.apply_one]
    exact DFunLike.congr_fun (disc_sub hp hc f g hf hg) x

private lemma sep_of_ratio {f g : C(E, ℂ)} (hf : Separates hc f) (hg : Separates hc g)
    (H : (0 : C(B, T)).Homotopy (ratio hp hc f g hf hg)) :
    Nonempty (f.HomotopyWith g (fun v ↦ Separates hc v)) := by
  let u := phase hp hc f hf; let v := phase hp hc g hg
  let W : C(unitInterval × E, T) :=
    u.comp ContinuousMap.snd +
      H.toContinuousMap.comp ⟨Prod.map id p, continuous_id.prodMap hp.continuous⟩
  have middle : (planar u).HomotopyWith (planar v) (fun F ↦ Separates hc F) := by
    refine
      { toContinuousMap := planar W, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }
    · intro e; apply congrArg (fun x : T ↦ (angle x : ℂ)); change u e + H (0, p e) = u e
      rw [H.apply_zero]; exact add_zero _
    · intro e; apply congrArg (fun x : T ↦ (angle x : ℂ)); change u e + H (1, p e) = v e
      rw [H.apply_one, ratio_at]; change u e + (v e - u e) = v e; abel
    · intro t
      exact
        planar_sep hc (u + (H.curry t).comp ⟨p, hp.continuous⟩)
          (shifted_odd hp hc u (phase_odd hp hc f hf) (H.curry t))
  exact ⟨((straighten hp hc f hf).trans middle).trans (straighten hp hc g hg).symm⟩

/-- **Unit discriminants detect the homotopy classes of planar separators.**

Let $p:E\to B$ be a covering with two sheets over every point. Suppose $f,g:E\to\mathbb C$ are
continuous and take different values on the two points of each fibre. A homotopy from $f$ to
$g$ that keeps the two values distinct at every time exists if and only if their unit
discriminants are freely homotopic as maps $B\to\mathbb R/\mathbb Z$. A unit discriminant is
twice the angular direction of the difference between the two values, read on the base.
Neither connectedness nor a choice of sheet is assumed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
theorem separating_homotopy_iff (f g : C(E, ℂ)) (hf : Separates hc f)
    (hg : Separates hc g) :
    Nonempty (f.HomotopyWith g (fun F ↦ Separates hc F)) ↔
      (discriminant hp hc f hf).Homotopic (discriminant hp hc g hg) := by
  constructor
  · rintro ⟨H⟩; exact disc_deforms hp hc hf hg H
  · rintro ⟨H⟩; obtain ⟨R⟩ := ratio_null_of_disc hp hc hf hg H
    exact sep_of_ratio hp hc hf hg R

theorem ratio_criterion (f g : C(E, ℂ)) (hf : Separates hc f) (hg : Separates hc g) :
    Nonempty (f.HomotopyWith g (fun F ↦ Separates hc F)) ↔
      (0 : C(B, T)).Homotopic (ratio hp hc f g hf hg) := by
  constructor
  · intro h; obtain ⟨H⟩ := (separating_homotopy_iff hp hc f g hf hg).mp h
    exact ratio_null_of_disc hp hc hf hg H
  · rintro ⟨H⟩; exact sep_of_ratio hp hc hf hg H

/-- **The discriminants of planar separators form one coset of doubled circle maps.**

Suppose a two-sheeted covering $p:E\to B$ admits a continuous planar separator $f$, a map into
$\mathbb C$ taking distinct values on the two sheets. Write $d_f:B\to\mathbb R/\mathbb Z$ for
its unit discriminant, twice the angular direction of the difference of the two observed
points. A continuous $d:B\to\mathbb R/\mathbb Z$ is itself the unit discriminant of a
separator if and only if $d=d_f+2h$ for some continuous $h:B\to\mathbb R/\mathbb Z$. This is
equality of maps, not just of homotopy classes.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
theorem disc_coset (f : C(E, ℂ)) (hf : Separates hc f) (d : C(B, T)) :
    (∃ (g : C(E, ℂ)) (hg : Separates hc g), discriminant hp hc g hg = d) ↔
      ∃ h : C(B, T), d = discriminant hp hc f hf + 2 • h := by
  constructor
  · rintro ⟨g, hg, rfl⟩; refine ⟨ratio hp hc f g hf hg, ?_⟩; rw [← disc_sub]; abel
  · rintro ⟨h, rfl⟩
    exact ⟨twist hp hc f hf h, twist_sep hp hc f hf h, disc_twist hp hc f hf h⟩

/-! ## The integral winding obstruction -/

abbrev winding {X : Type*} [TopologicalSpace X] (d : C(X, T)) {x : X} (c : Path x x) :=
  AddCircle.windingNumber (.of (.mk (c.map d.continuous)))

private abbrev modOne : ℝ →+ T :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples 1)

private abbrev universal : IsCoveringMap modOne :=
  AddCircle.isCoveringMap_coe 1

private lemma half_even (k : ℤ) : modOne ((k : ℝ) / 2) = 0 ↔ Even k := by
  rw [show modOne ((k : ℝ) / 2) = ((k / 2 : ℝ) : T) from rfl, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨z, h⟩; refine ⟨z, ?_⟩; rw [zsmul_eq_mul, mul_one] at h
    exact_mod_cast (show (k : ℝ) = (z : ℝ) + z by linarith)
  · rintro ⟨z, rfl⟩; refine ⟨z, ?_⟩; rw [zsmul_eq_mul, mul_one, Int.cast_add]; ring

lemma endpoint_phase (f : C(E, ℂ)) (hf : Separates hc f) {b : B} (c : Path b b)
    (e : p ⁻¹' {b}) :
    phase hp hc f hf (hp.monodromy (.mk c) e).val =
      phase hp hc f hf e.val + ((winding (discriminant hp hc f hf) c / 2 : ℝ) : T) := by
  let u := phase hp hc f hf; let d := discriminant hp hc f hf
  let A := hp.liftPath c.toContinuousMap e.val (c.source.trans e.property.symm)
  have hA (t : unitInterval) : p (A t) = c t :=
    congrFun (hp.liftPath_lifts c.toContinuousMap e.val (c.source.trans e.property.symm)) t
  let a : ℝ := (AddCircle.equivIco 1 0 (u (A 0))).val
  have ha : modOne a = u (A 0) := AddCircle.coe_equivIco
  let v := u.comp A; let L := universal.liftPath v a ha.symm
  have hl (t : unitInterval) : modOne (L t) = u (A t) :=
    congrFun (universal.liftPath_lifts v a ha.symm) t
  let K : C(unitInterval, ℝ) := 2 • L
  have hk : ((↑) : ℝ → T) ∘ K = c.map d.continuous := by
    funext t
    change modOne (2 • L t) = d (c t); rw [map_nsmul, hl, ← hA]
    exact (disc_at hp hc f hf _).symm
  have hw := AddCircle.windingNumber_eq_div (c.map d.continuous) K hk
  change (winding d c : ℝ) = (2 • L 1 - 2 • L 0) / 1 at hw
  rw [div_one, two_nsmul, two_nsmul] at hw
  have h0 : A 0 = e.val := hp.liftPath_zero ..
  change u (A 1) = u e.val + modOne ((winding d c : ℝ) / 2)
  rw [← h0, ← hl, ← hl, ← map_add]; congr 1; linarith

private lemma same_sheet (f : C(E, ℂ)) (hf : Separates hc f) {e y : E} (h : p y = p e) :
    phase hp hc f hf y = phase hp hc f hf e ↔ y = e := by
  constructor
  · intro eq; by_contra ne; rw [← other_eq hc h ne, phase_odd hp hc f hf e] at eq
    exact shifted_ne _ eq
  · rintro rfl; rfl

/-- **An observed sheet returns precisely when the unit discriminant winds evenly.**

Let $p:E\to B$ be a two-sheeted covering and $f:E\to\mathbb C$ a continuous map distinguishing
the two points of every fibre. For a loop $c$ based at $b$ and a sheet $e$ over $b$, the lift
starting at $e$ ends at $e$ if and only if the integer winding of $d_f\circ c$ is even. Here
$d_f:B\to\mathbb R/\mathbb Z$ is the unit discriminant obtained by squaring the unit direction
of the difference of the observations in each fibre. Winding uses the positive period-one
direction.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, pp. 68–69, for the endpoint permutation of a covering and
§1.1, Theorem 1.10, pp. 32–33, for odd circle winding in the sphere argument. The assertion
for a double-cover discriminant is derived here. -/
theorem returns_iff_even (f : C(E, ℂ)) (hf : Separates hc f) {b : B} (c : Path b b)
    (e : p ⁻¹' {b}) :
    hp.monodromy (.mk c) e = e ↔ Even (winding (discriminant hp hc f hf) c) := by
  let y := hp.monodromy (.mk c) e
  rw [← Subtype.val_inj, ← same_sheet hp hc f hf (y.property.trans e.property.symm),
    endpoint_phase, add_eq_left]
  exact half_even _

lemma exchanges_iff_odd (f : C(E, ℂ)) (hf : Separates hc f) {b : B} (c : Path b b)
    (e : p ⁻¹' {b}) :
    (hp.monodromy (.mk c) e).val = other hc e.val ↔
      Odd (winding (discriminant hp hc f hf) c) := by
  rw [← Int.not_even_iff_odd, ← returns_iff_even hp hc f hf c e]; constructor
  · intro eq fixed; apply other_ne hc e.val
    exact eq.symm.trans (congrArg Subtype.val fixed)
  · intro ne
    exact
      (other_eq hc ((hp.monodromy (.mk c) e).property.trans e.property.symm)
          (fun h ↦ ne (Subtype.ext h))).symm

/-- **A finite-order loop exchanging the sheets obstructs planar separation.**

Let $p:E\to B$ be a covering with exactly two points in every fibre. Suppose a based loop
represents an element of finite order in the fundamental group and its lifted path from one of
the two sheets does not return to that sheet. Then no continuous map $E\to\mathbb C$
distinguishes the two points in every fibre.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.3, pp. 68–69, for the endpoint permutation of a covering and
§1.1, Theorem 1.10, pp. 32–33, for odd circle winding in the sphere argument. The assertion
for a double-cover discriminant is derived here. -/
theorem torsion_obstruction {b : B} (c : Path b b) (e : p ⁻¹' {b})
    (fin : IsOfFinOrder (.of (.mk c) : FundamentalGroup B b))
    (sw : hp.monodromy (.mk c) e ≠ e) : ¬∃ f : C(E, ℂ), Separates hc f := by
  rintro ⟨f, hf⟩; let d := discriminant hp hc f hf
  let g : FundamentalGroup B b := .of (.mk c)
  let h := (AddCircle.windingNumberIso (d b)).toMonoidHom.comp (FundamentalGroup.map d b)
  obtain ⟨k, hk, hg⟩ := fin.exists_pow_eq_one
  have zero : (h g) ^ k = 1 := by rw [← map_pow, show g ^ k = 1 from hg, map_one]
  have eq := congrArg Multiplicative.toAdd zero
  change (k : ℕ) • winding d c = 0 at eq; rw [nsmul_eq_mul] at eq
  have hw : winding d c = 0 := (mul_eq_zero.mp eq).resolve_left (by exact_mod_cast hk.ne')
  apply sw; apply (returns_iff_even hp hc f hf c e).mpr; change Even (winding d c); rw [hw]
  exact ⟨0, by simp⟩

/-! ## Embeddings, circle covers and the real projective plane -/

include hp in
/-- **Planar separation is equivalent to a closed embedding over the base.**

Let $p:E\to B$ be a covering map with exactly two points over each $b$, and let $f:E\to\mathbb
C$ be continuous. The map $e\mapsto(p(e),f(e))$ is a topological embedding with closed image
in $B\times\mathbb C$ if and only if $f$ takes distinct values on the two points of every
fibre. No Hausdorff assumption on the base is needed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for the normalized
antipodal difference on the two-sphere. The statement for double covers is derived here. -/
theorem closed_embedding_iff (f : C(E, ℂ)) :
    IsClosedEmbedding (fun e ↦ (p e, f e)) ↔ Separates hc f := by
  constructor
  · intro h e eq; exact other_ne hc e (h.injective (Prod.ext (other_proj hc e) eq.symm))
  · intro hs
    apply
      IsClosedEmbedding.of_continuous_injective_isClosedMap
        (hp.continuous.prodMk f.continuous)
    · intro e y he; have heq : p e = p y := congrArg Prod.fst he; by_contra h
      have hy := other_eq hc heq.symm (Ne.symm h)
      exact hs e ((congrArg Prod.snd he).trans (congrArg f hy).symm)
    · have pf : IsProperMap p :=
        hp.isProperMap_iff_finite_preimage_singleton.mpr fun b ↦
          finite_coe_iff.mp (Nat.finite_of_card_ne_zero ((hc b).trans_ne (by decide)))
      have eg : IsClosedEmbedding (fun e ↦ (e, f e)) := by
        refine ⟨isEmbedding_graph f.continuous, ?_⟩
        have eq : range (fun e ↦ (e, f e)) = {z : E × ℂ | f z.1 = z.2} := by
          ext z
          constructor
          · rintro ⟨a, rfl⟩; rfl
          · intro h; exact ⟨z.1, Prod.ext rfl h⟩
        rw [eq]; exact isClosed_eq (f.continuous.comp continuous_fst) continuous_snd
      exact
        ((pf.prodMap (IsClosedEmbedding.id.isProperMap : IsProperMap (id : ℂ → ℂ))).comp
            eg.isProperMap).isClosedMap

namespace CircleCover
lemma two_sheets (x : T) : Nat.card (doubleMap ⁻¹' {x}) = 2 := by
  obtain ⟨z, rfl⟩ :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) 2).surjective x
  let a : doubleMap ⁻¹' {doubleMap z} := ⟨z, rfl⟩
  let b : doubleMap ⁻¹' {doubleMap z} := ⟨z + halfTurn, twice_shift z⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, fun e ↦ shifted_ne z (congrArg Subtype.val e).symm, ?_⟩
  apply eq_univ_of_forall; intro w; rcases same_double w.property with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

lemma other_half (x : T) : other two_sheets x = x + halfTurn :=
  other_eq two_sheets (twice_shift x) (shifted_ne x)

private def times (k : ℤ) : C(T, T) :=
  k • ContinuousMap.id _

private lemma id_odd : OddPhase two_sheets (ContinuousMap.id T) :=
  other_half

lemma attainable (d : C(T, T)) :
    (∃ (f : C(T, ℂ)) (hf : Separates two_sheets f),
        discriminant powerCover two_sheets f hf = d) ↔
      ∃ h : C(T, T), d = ContinuousMap.id T + 2 • h := by
  let f := planar (ContinuousMap.id T); let hf := planar_sep two_sheets _ id_odd
  have eq : discriminant powerCover two_sheets f hf = ContinuousMap.id T := by
    ext b
    obtain ⟨e, rfl⟩ := onto two_sheets b; rw [disc_at]
    change 2 • phase powerCover two_sheets (planar _) _ e = doubleMap e
    rw [phase_planar powerCover two_sheets _ id_odd]; rfl
  exact (disc_coset powerCover two_sheets f hf d).trans (by rw [eq])

def oddObservation (k : ℤ) : C(T, ℂ) :=
  twist powerCover two_sheets (planar (ContinuousMap.id T)) (planar_sep two_sheets _ id_odd)
    (times k)

lemma odd_separates (k : ℤ) : Separates two_sheets (oddObservation k) :=
  twist_sep powerCover two_sheets (planar (ContinuousMap.id T))
    (planar_sep two_sheets _ id_odd) (times k)

lemma odd_discriminant (k : ℤ) :
    discriminant powerCover two_sheets (oddObservation k) (odd_separates k) =
      (1 + 2 * k) • ContinuousMap.id T := by
  let f := planar (ContinuousMap.id T); have hf := planar_sep two_sheets _ id_odd
  have z := disc_twist powerCover two_sheets f hf (times k)
  ext x; obtain ⟨v, rfl⟩ := onto two_sheets x
  have eq := DFunLike.congr_fun z (doubleMap v); refine eq.trans ?_
  change
    discriminant powerCover two_sheets f hf (doubleMap v) + 2 • (k • doubleMap v) =
      (1 + 2 * k) • doubleMap v
  rw [disc_at, phase_planar powerCover two_sheets _ id_odd]
  change doubleMap v + 2 • (k • doubleMap v) = _
  rw [add_zsmul, one_zsmul, mul_zsmul, two_nsmul]; abel

lemma observation_at (k : ℤ) (x : T) :
    oddObservation k x = (((1 + 2 * k) • x).toCircle : ℂ) := by
  let f := planar (ContinuousMap.id T); have h := id_odd
  change planar (phase powerCover two_sheets f (planar_sep _ _ h) + (times k).comp _) x = _
  rw [phase_planar powerCover two_sheets _ h, planar_apply]
  apply congrArg (fun a : T ↦ (a.toCircle : ℂ)); change x + k • (2 • x) = (1 + 2 * k) • x
  rw [add_zsmul, one_zsmul, mul_comm (2 : ℤ) k, mul_zsmul]; rfl

private lemma wind_linear (k : ℤ) :
    winding (k • ContinuousMap.id T) (AddCircle.zsmulLoop 1 0 1) = k := by
  let c := AddCircle.zsmulLoop 1 0 1
  let l : C(unitInterval, ℝ) :=
    ⟨fun t ↦ (k : ℝ) * t, continuous_const.mul continuous_subtype_val⟩
  have h : modOne ∘ l = (c.map (times k).continuous) := by
    funext t
    change modOne ((k : ℝ) * t) = k • c t; rw [← zsmul_eq_mul, map_zsmul]; congr 1
    simp [c, AddCircle.zsmulLoop, modOne]
  apply Int.cast_injective (α := ℝ)
  change (AddCircle.windingNumber (.of (.mk (c.map (times k).continuous))) : ℝ) = (k : ℝ)
  rw [AddCircle.windingNumber_eq_div _ l h]; change (((k : ℝ) * 1 - k * 0) / 1) = _; ring

/-! ## Degrees of the discriminants on a circle base -/

local notation "generator" => AddCircle.zsmulLoop 1 0 1
private def pathArgument (f : C(T, T)) : C(unitInterval, ℝ) :=
  let c := f.comp (generator).toContinuousMap
  let a : ℝ := (AddCircle.equivIco 1 0 (c 0)).val
  universal.liftPath c a (show c 0 = modOne a from AddCircle.coe_equivIco.symm)

private lemma arg_proj (f : C(T, T)) (t : unitInterval) :
    modOne (pathArgument f t) = f (generator t) := by
  let c := f.comp (generator).toContinuousMap
  let a : ℝ := (AddCircle.equivIco 1 0 (c 0)).val
  exact
    congrFun
      (universal.liftPath_lifts c a (show c 0 = modOne a from AddCircle.coe_equivIco.symm))
      t

private lemma deg_calc (f : C(T, T)) (L : C(unitInterval, ℝ))
    (h : ∀ t, modOne (L t) = f (generator t)) : (winding f generator : ℝ) = L 1 - L 0 := by
  simpa only [div_one] using
    AddCircle.windingNumber_eq_div ((generator).map f.continuous) L (funext h)

private lemma wind_sub (f g : C(T, T)) :
    winding (g - f) generator = winding g generator - winding f generator := by
  let L := pathArgument g - pathArgument f
  have h (t : unitInterval) : modOne (L t) = (g - f) (generator t) := by
    change modOne (_ - _) = g _ - f _; rw [map_sub, arg_proj, arg_proj]
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_sub, deg_calc _ L h, deg_calc _ _ (arg_proj g), deg_calc _ _ (arg_proj f)]
  change (pathArgument g 1 - pathArgument f 1) - (pathArgument g 0 - pathArgument f 0) = _
  ring

private lemma null_wind (f : C(T, T)) (H : (0 : C(T, T)).Homotopy f) :
    winding f generator = 0 := by
  have h₀ (x : T) : H (0, x) = modOne ((0 : C(T, ℝ)) x) :=
    (H.apply_zero x).trans (map_zero modOne).symm
  let L := universal.liftHomotopy H.toContinuousMap (0 : C(T, ℝ)) h₀
  let g := L.comp ((ContinuousMap.const _ 1).prodMk (generator).toContinuousMap)
  have hg (t : unitInterval) : modOne (g t) = f (generator t) :=
    (congrFun (universal.liftHomotopy_lifts H.toContinuousMap (0 : C(T, ℝ)) h₀)
          (1, generator t)).trans
      (H.apply_one _)
  apply Int.cast_injective (α := ℝ); rw [deg_calc _ g hg]
  change L (1, generator 1) - L (1, generator 0) = (0 : ℤ); rw [Path.target, Path.source]
  simp

private lemma circ_generated (g : FundamentalGroup T 0) :
    ∃ n : ℤ, g = (.of (.mk generator) : FundamentalGroup T 0) ^ n := by
  let e := AddCircle.windingNumberIso (0 : T)
  let z : FundamentalGroup T 0 := .of (.mk generator)
  have hz : e z = Multiplicative.ofAdd (1 : ℤ) :=
    Multiplicative.toAdd.injective (AddCircle.windingNumber_zsmulLoop 0 1)
  refine ⟨(e g).toAdd, e.injective ?_⟩; change _ = e (z ^ _); rw [map_zpow, hz]
  apply Multiplicative.toAdd.injective; change (e g).toAdd = (e g).toAdd • (1 : ℤ); simp

private lemma null_of_wind (f : C(T, T)) (h : winding f generator = 0) :
    (0 : C(T, T)).Homotopic f := by
  let _ : LocallyPathConnectedSpace T :=
    (QuotientAddGroup.isQuotientMap_mk
        (AddSubgroup.zmultiples (1 : ℝ))).locallyPathConnectedSpace
  let a : ℝ := (AddCircle.equivIco 1 0 (f 0)).val
  have ha : modOne a = f 0 := AddCircle.coe_equivIco
  have le :
    (FundamentalGroup.map f 0).range ≤
      (FundamentalGroup.mapOfEq ⟨modOne, universal.continuous⟩ ha).range := by
    rintro _ ⟨g, rfl⟩; obtain ⟨n, rfl⟩ := circ_generated g
    have hz : FundamentalGroup.map f 0 (.of (.mk generator)) = 1 := by
      apply (AddCircle.windingNumberIso (f 0)).injective; rw [map_one]
      exact Multiplicative.toAdd.injective h
    rw [map_zpow, hz, one_zpow]; exact Subgroup.one_mem _
  obtain ⟨L, hl, _⟩ := universal.existsUnique_continuousMap_lifts_of_range_le ha le
  exact
    ⟨{ toFun := fun z ↦ modOne ((z.1 : ℝ) * L z.2),
        continuous_toFun :=
          universal.continuous.comp
            ((continuous_subtype_val.comp continuous_fst).mul
              (L.continuous.comp continuous_snd)),
        map_zero_left := fun x ↦ by change modOne (0 * L x) = 0; simp,
        map_one_left := fun x ↦ by
          change modOne (1 * L x) = _; rw [one_mul]
          exact congrFun hl.2 x }⟩

private lemma circ_homotopic (f g : C(T, T)) :
    f.Homotopic g ↔ winding f generator = winding g generator := by
  constructor
  · rintro ⟨H⟩
    have J : (0 : C(T, T)).Homotopy (g - f) :=
      { toContinuousMap := H.toContinuousMap - f.comp ContinuousMap.snd
        map_zero_left := fun x ↦ by change H (0, x) - f x = 0; rw [H.apply_zero, sub_self]
        map_one_left := fun x ↦ by change H (1, x) - f x = _; rw [H.apply_one]; rfl }
    have eq := null_wind _ J; rw [wind_sub] at eq; exact (sub_eq_zero.mp eq).symm
  · intro h; obtain ⟨J⟩ := null_of_wind (g - f) (by rw [wind_sub, h, sub_self])
    refine
      ⟨{ toContinuousMap := f.comp ContinuousMap.snd + J.toContinuousMap,
          map_zero_left := ?_, map_one_left := ?_ }⟩
    · intro x; change f x + J (0, x) = f x; rw [J.apply_zero]; exact add_zero _
    · intro x; change f x + J (1, x) = g x; rw [J.apply_one]
      change f x + (g x - f x) = g x; abel

theorem classes_by_degree {q : E → T} (hq : IsCoveringMap q)
    (h₂ : ∀ b, Nat.card (q ⁻¹' {b}) = 2) (f g : C(E, ℂ)) (hf : Separates h₂ f)
    (hg : Separates h₂ g) :
    Nonempty (f.HomotopyWith g (fun F ↦ Separates h₂ F)) ↔
      winding (discriminant hq h₂ f hf) generator =
        winding (discriminant hq h₂ g hg) generator :=
  (separating_homotopy_iff hq h₂ f g hf hg).trans (circ_homotopic ..)

private lemma twice_degree (h : C(T, T)) :
    winding (2 • h) generator = 2 * winding h generator := by
  have eq := wind_sub (-h) h; have en := wind_sub h 0
  have hz : winding (0 : C(T, T)) generator = 0 :=
    null_wind _ (ContinuousMap.Homotopy.refl _)
  rw [hz, zero_sub, zero_sub] at en
  rw [en, sub_neg_eq_add, sub_neg_eq_add, ← two_nsmul] at eq; simpa [two_mul] using eq

/-- **The connected circle double cover has exactly the odd unit-discriminant degrees.**

Let $p:T\to T$ be multiplication by two on $T=\mathbb R/\mathbb Z$. An integer $k$ is the
winding along the positive generator of the unit discriminant of some continuous planar
separator if and only if $k$ is odd. A separator takes distinct values on $x$ and $x+1/2$ for
every $x$; its unit discriminant at $2x$ is the square of the unit direction of their
difference. Degrees can be negative.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for the positive generator of the
circle, and Theorem 1.10, pp. 32–33, for the antipodal difference construction. The set of
attainable degrees is derived here. -/
lemma odd_degrees (k : ℤ) :
    (∃ (f : C(T, ℂ)) (hf : Separates two_sheets f),
        winding (discriminant powerCover two_sheets f hf) generator = k) ↔
      Odd k := by
  constructor
  · rintro ⟨f, hf, rfl⟩; let d := discriminant powerCover two_sheets f hf
    obtain ⟨h, he⟩ := (attainable d).mp ⟨f, hf, rfl⟩
    have eq := wind_sub (ContinuousMap.id T) d
    have hx : d - ContinuousMap.id T = 2 • h := by rw [he]; abel
    have hi : winding (ContinuousMap.id T) generator = 1 := by simpa using wind_linear 1
    rw [hx, twice_degree, hi] at eq; change Odd (winding d generator)
    exact ⟨winding h generator, by omega⟩
  · rintro ⟨n, rfl⟩; refine ⟨oddObservation n, odd_separates n, ?_⟩
    rw [odd_discriminant, wind_linear]; ring

lemma observation_degree (n : ℤ) :
    winding (discriminant powerCover two_sheets (oddObservation n) (odd_separates n))
        generator =
      1 + 2 * n :=
  by rw [odd_discriminant, wind_linear]

end CircleCover


namespace Split

variable (X : Type*) [TopologicalSpace X]
local notation "fstBool" => (Prod.fst : X × Bool → X)
lemma covering : IsCoveringMap fstBool := by
  intro b
  suffices h : IsEvenlyCovered fstBool b Bool from h.to_isEvenlyCovered_preimage
  let h : (fstBool ⁻¹' univ) ≃ₜ (↥(univ : Set X)) × Bool :=
    { toFun z := (⟨z.val.1, trivial⟩, z.val.2)
      invFun z := ⟨(z.1.val, z.2), trivial⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun :=
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _ }
  exact ⟨inferInstance, univ, trivial, isOpen_univ, by simp, h, fun _ ↦ rfl⟩

private def labels (b : X) : Bool ≃ fstBool ⁻¹' {b} where
  toFun i := ⟨(b, i), rfl⟩
  invFun e := e.val.2
  left_inv _ := rfl
  right_inv e := Subtype.ext (Prod.ext e.property.symm rfl)

omit [TopologicalSpace X] in
lemma two_sheets (b : X) : Nat.card (fstBool ⁻¹' {b}) = 2 :=
  (Nat.card_congr (labels X b)).symm.trans (by simp)

omit [TopologicalSpace X] in
lemma other_flip (b : X) (i : Bool) : other (two_sheets X) (b, i) = (b, !i) :=
  other_eq _ rfl (fun h ↦ by have eq := congrArg Prod.snd h; cases i <;> contradiction)

private def signAngle : C(X × Bool, T) :=
  (⟨fun i : Bool ↦ if i then halfTurn else 0, continuous_of_discreteTopology⟩ :
        C(Bool, T)).comp
    ContinuousMap.snd

private lemma sign_odd : OddPhase (two_sheets X) (signAngle X) := by
  rintro ⟨b, i⟩; rw [other_flip]; cases i
  · change halfTurn = 0 + halfTurn; rw [zero_add]
  · change 0 = halfTurn + halfTurn; exact half_twice.symm

private lemma sign_disc :
    discriminant (covering X) (two_sheets X) (planar (signAngle X))
        (planar_sep _ _ (sign_odd X)) =
      0 := by
  ext b; change discriminant (covering X) _ _ _ (fstBool (b, false)) = 0
  rw [disc_at, phase_planar _ _ _ (sign_odd X)]; exact nsmul_zero 2

theorem attainable (d : C(X, T)) :
    (∃ (f : C(X × Bool, ℂ)) (hf : Separates (two_sheets X) f),
        discriminant (covering X) (two_sheets X) f hf = d) ↔
      ∃ h : C(X, T), d = 2 • h := by
  let v := planar (signAngle X); let hv := planar_sep _ _ (sign_odd X)
  have hd : discriminant (covering X) (two_sheets X) v hv = 0 := sign_disc X
  exact (disc_coset (covering X) (two_sheets X) v hv d).trans (by rw [hd]; simp)

/-- **The split circle double cover has exactly the even unit-discriminant degrees.**

Let $p:T\times\{0,1\}\to T$ project two disjoint unit circles to $T=\mathbb R/\mathbb Z$. An
integer $k$ occurs as the degree on the positive generator of a separator’s unit discriminant
if and only if $k$ is even. A separator consists of two continuous maps from $T$ to $\mathbb
C$ whose values are distinct at each point; its unit discriminant is the square of the unit
direction of their difference.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.7, pp. 29–30, for the positive generator of the
circle, and Theorem 1.10, pp. 32–33, for the antipodal difference construction. The set of
attainable degrees is derived here. -/
theorem even_degrees (k : ℤ) :
    (∃ (f : C(T × Bool, ℂ)) (hf : Separates (two_sheets T) f),
        winding (discriminant (covering T) (two_sheets T) f hf)
            (AddCircle.zsmulLoop 1 0 1) =
          k) ↔
      Even k := by
  constructor
  · rintro ⟨f, hf, rfl⟩; let d := discriminant (covering T) (two_sheets T) f hf
    obtain ⟨h, eq⟩ := (attainable T d).mp ⟨f, hf, rfl⟩
    change Even (winding d _); rw [eq, CircleCover.twice_degree]; exact ⟨_, two_mul _⟩
  · rintro ⟨j, rfl⟩; let h : C(T, T) := j • ContinuousMap.id _
    obtain ⟨f, hf, eq⟩ := (attainable T (2 • h)).mpr ⟨h, rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [eq, CircleCover.twice_degree,
      show winding h (AddCircle.zsmulLoop 1 0 1) = j from CircleCover.wind_linear j,
      two_mul]

end Split

namespace ProjectivePlane
open Metric
open scoped LinearAlgebra.Projectivization
local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "S" => sphere (0:V) 1

local notation:max "lineOf" v:arg =>
  Projectivization.mk ℝ (Subtype.val v) (ne_zero_of_mem_sphere one_ne_zero v)
private lemma line_neg (v : S) : lineOf(-v) = lineOf v :=
  (Projectivization.mk_eq_mk_iff' ..).mpr ⟨(-1 : ℝ), neg_one_smul ℝ v.val⟩

theorem no_embedding (f : C(S, ℂ)) : ¬Injective (fun x : S ↦ (lineOf x, f x)) := by
  intro inj; let h := Complex.orthonormalBasisOneI.repr
  obtain ⟨v, e⟩ :=
    MathlibExt.Topology.Homotopy.BorsukUlamWanted.borsukUlam (fun x : S ↦ h (f x))
      (h.continuous.comp f.continuous)
  exact ne_neg_of_mem_unit_sphere ℝ v (inj (Prod.ext (line_neg v).symm (h.injective e)))

/-- **The sphere over the real projective plane is not a pullback of circle squaring.**

Let $S^2$ be the Euclidean unit sphere in $\mathbb R^3$ and let $p:S^2\to\mathbb{RP}^2$ send a
point to the real line it spans. For every continuous $d:\mathbb{RP}^2\to\mathbb R/\mathbb Z$,
there is no homeomorphism from $S^2$ to $\{(b,u):2u=d(b)\}$ whose first coordinate is $p$. The
second coordinate in this putative model takes values in $\mathbb R/\mathbb Z$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Theorem 1.10 and its proof, pp. 32–33, for equality at
antipodal points of every continuous planar map on the two-sphere. The consequence for
squaring pullbacks is derived here. -/
theorem no_root_model (d : C(ℙ ℝ V, T)) : ¬∃ H : S ≃ₜ RootOf d, ∀ v, (H v).fst = lineOf v := by
  rintro ⟨H, h⟩; let u := readRoot d H; apply no_embedding (planar u); intro v w eq
  apply H.injective; apply Subtype.ext; apply Prod.ext
  · exact (h v).trans ((congrArg Prod.fst eq).trans (h w).symm)
  · apply angle.injective; apply Subtype.ext; exact congrArg Prod.snd eq

end ProjectivePlane

end DoubleCoverSeparator
