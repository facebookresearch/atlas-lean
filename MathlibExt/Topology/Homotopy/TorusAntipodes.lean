/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic

/-! # Planar separation of diagonal torus antipodes

Circle phases use additive turns. A lift to the real plane records the two coordinate
windings. For a phase respecting the half-turn, its half-diagonal displacement is half
their sum and differs from a half-integer by an integer.
-/

public noncomputable section
open NormedSpace Set Function Topology ContinuousMap unitInterval
namespace TorusAntipodes

abbrev T := UnitAddCircle × UnitAddCircle
private abbrev V := ℝ × ℝ
abbrev half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
def antipode (x : T) : T := x + (half, half)
abbrev Equivariant (f : T → UnitAddCircle) : Prop := ∀ x, f (antipode x) = f x + half
private abbrev modOne : ℝ → UnitAddCircle := (↑)
private abbrev project : V → T := Prod.map modOne modOne
private lemma cproj : Continuous project :=
  (AddCircle.continuous_mk' _).prodMap (AddCircle.continuous_mk' _)
private lemma qproj : IsQuotientMap project :=
  ((QuotientAddGroup.isOpenQuotientMap_mk : IsOpenQuotientMap modOne).prodMap
    QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
private abbrev cov := AddCircle.isCoveringMap_coe (1 : ℝ)
private abbrev e₁ : V := (1, 0)
private abbrev e₂ : V := (0, 1)
private abbrev d : V := (1/2, 1/2)
private lemma half_half : half + half = 0 := by
  rw [← AddCircle.coe_add, show 1 / 2 + 1 / 2 = (1 : ℝ) by norm_num, AddCircle.coe_period]
@[simp] theorem antipode_twice (x : T) : antipode (antipode x) = x := by
  ext <;> simp [antipode, add_assoc, half_half]
private lemma add_proj (u v : V) : project (u + v) = project u + project v := rfl
private lemma proj_e₁ : project e₁ = 0 := Prod.ext (AddCircle.coe_period _) rfl
private lemma proj_e₂ : project e₂ = 0 := Prod.ext rfl (AddCircle.coe_period _)
private lemma proj_half (z : V) : project (z + d) = antipode (project z) := rfl
private lemma ints {v : ℝ} (h : modOne v = 0) : ∃ n : ℤ, (n : ℝ) = v := by
  simpa [zsmul_eq_mul] using (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h
private lemma int_zero (n : ℤ) : modOne (n : ℝ) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n, by simp [zsmul_eq_mul]⟩

private lemma lift_exists (f : C(T, UnitAddCircle)) :
    ∃ F : C(V, ℝ), ∀ z, modOne (F z) = f (project z) := by
  let g := f.comp (⟨project, cproj⟩ : C(V, T))
  obtain ⟨a, ha⟩ := (QuotientAddGroup.mk_surjective (g 0) : ∃ a, modOne a = g 0)
  obtain ⟨F, h, _⟩ := cov.existsUnique_continuousMap_lifts g 0 a ha
  exact ⟨F, fun z ↦ congrFun h.2 z⟩

private lemma increment (F : C(V, ℝ)) (v : V) {a : UnitAddCircle}
    (h : ∀ z, modOne (F (z + v)) = modOne (F z) + a) (z : V) :
    F (z + v) - F z = F v - F 0 := by
  let b (w : V) := F (w + v) - F w
  have cb : Continuous b :=
    (F.continuous.comp (continuous_id.add continuous_const)).sub F.continuous
  have k (w : V) : modOne (b w) = a := by
    change modOne (F (w + v)) - modOne (F w) = a; rw [h]; abel
  simpa [b] using cov.const_of_comp cb (fun u w ↦ (k u).trans (k w).symm) z 0

private def along (v : V) (hv : project v = 0) : Path (0 : T) 0 where
  toFun t := project (t.val • v)
  continuous_toFun := cproj.comp (continuous_subtype_val.smul continuous_const)
  source' := by simp; rfl
  target' := by simpa

private def w (f : C(T, UnitAddCircle)) (v : V) (hv : project v = 0) : ℤ :=
  AddCircle.windingNumber (.of (.mk ((along v hv).map f.continuous)))

/-- **The winding pair of a torus-to-circle map.** Traverse the two coordinate circles
positively, with the unused coordinate at zero, and take the winding numbers of their
images. The target basepoint is the image of the torus origin.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The proof of Theorem 1.10, pp. 32–33, uses the
normalized difference and odd equatorial winding for the sphere. -/
def windings (f : C(T, UnitAddCircle)) : ℤ × ℤ := (w f e₁ proj_e₁, w f e₂ proj_e₂)
private lemma calc_w (f : C(T, UnitAddCircle)) (F : C(V, ℝ)) (h : ∀ z, modOne (F z) = f (project z))
    (v : V) (hv : project v = 0) : (w f v hv : ℝ) = F v - F 0 := by
  let g : C(I, ℝ) := ⟨fun t ↦ F (t.val • v),
    F.continuous.comp (continuous_subtype_val.smul continuous_const)⟩
  have he := AddCircle.windingNumber_eq_div ((along v hv).map f.continuous) g
    (funext fun t ↦ h _)
  exact he.trans (by simp [g])
private lemma period (f : C(T, UnitAddCircle)) (F : C(V, ℝ)) (h : ∀ z, modOne (F z) = f (project z))
    (v : V) (hv : project v = 0) (z : V) : F (z + v) = F z + w f v hv := by
  have e := increment F v (a := 0) (fun y ↦ by rw [h, h, add_proj, hv, add_zero, add_zero]) z
  rw [calc_w f F h]; linarith

def character (m n : ℤ) : C(T, UnitAddCircle) :=
  ⟨fun x ↦ m • x.1 + n • x.2,
    ((continuous_zsmul m).comp continuous_fst).add ((continuous_zsmul n).comp continuous_snd)⟩
private def linear (m n : ℤ) : C(V, ℝ) :=
  ⟨fun x ↦ (m : ℝ) * x.1 + (n : ℝ) * x.2, by fun_prop⟩
private lemma proj_linear (m n : ℤ) (z : V) :
    modOne (linear m n z) = character m n (project z) := by
  change modOne ((m : ℝ) * z.1 + (n : ℝ) * z.2) = _
  rw [← zsmul_eq_mul, ← zsmul_eq_mul]; rfl

theorem windings_character (m n : ℤ) : windings (character m n) = (m, n) := by
  apply Prod.ext <;> apply Int.cast_injective (α := ℝ)
  · exact (calc_w _ _ (proj_linear m n) e₁ proj_e₁).trans (by simp [linear])
  · exact (calc_w _ _ (proj_linear m n) e₂ proj_e₂).trans (by simp [linear])

private lemma half_increment {f : C(T, UnitAddCircle)} (hf : Equivariant f) (F : C(V, ℝ))
    (h : ∀ z, modOne (F z) = f (project z)) (z : V) :
    F (z+d) - F z = ((windings f).1 + (windings f).2 : ℝ) / 2 := by
  have k := increment F d (a := half) (fun y ↦ by rw [h, h, proj_half, hf])
  have eq : d + d = e₁ + e₂ := by apply Prod.ext <;> norm_num
  have p := period f F h e₂ proj_e₂ e₁
  have a := calc_w f F h e₁ proj_e₁
  have b := k d
  rw [eq] at b; change F (z+d) - F z = ((w f e₁ proj_e₁ : ℝ) + w f e₂ proj_e₂) / 2
  linarith [k z]

/-- **The two coordinate windings of an antipodal torus phase have odd sum.** A map to the
angular circle that sends simultaneous half-turns of the torus to a half-turn has
windings of opposite parity. Neither winding has to be positive.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The proof of Theorem 1.10, pp. 32–33, uses the
normalized difference and odd equatorial winding for the sphere. -/
theorem odd_sum {f : C(T, UnitAddCircle)} (hf : Equivariant f) :
    Odd ((windings f).1 + (windings f).2) := by
  obtain ⟨F, h⟩ := lift_exists f
  have inc := half_increment hf F h 0
  rw [zero_add] at inc
  have k : modOne ((F d - F 0) - 1/2) = 0 := by
    change modOne (F d) - modOne (F 0) - half = 0; rw [h, h]
    rw [show project d = antipode (project 0) by simpa only [zero_add] using proj_half 0, hf]; abel
  obtain ⟨n, hn⟩ := ints k
  refine ⟨n, ?_⟩
  exact_mod_cast (show ((windings f).1 : ℝ) + (windings f).2 = 2*(n : ℝ)+1 by linarith)

/-- **Antipodal characters on the two-torus.** The character $(x,y)\mapsto mx+ny$
carries simultaneous half-turns to a half-turn exactly when $m+n$ is odd.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The proof of Theorem 1.10, pp. 32–33, uses the
normalized difference and odd equatorial winding for the sphere. -/
theorem character_equivariant_iff (m n : ℤ) : Equivariant (character m n) ↔ Odd (m+n) := by
  refine ⟨fun h ↦ by simpa only [windings_character] using odd_sum h, ?_⟩
  rintro ⟨k, hk⟩ x
  have he : (m + n) • half = half := by
    rw [hk, add_smul, one_smul, mul_comm, mul_smul, two_smul, half_half, smul_zero, zero_add]
  change m • (x.1 + half) + n • (x.2 + half) = _
  rw [smul_add, smul_add]; change _ = (m • x.1 + n • x.2) + half
  calc
    _ = (m • x.1 + n • x.2) + (m • half + n • half) := by abel
    _ = _ := by rw [← add_smul, he]

private lemma residual_lift (f : C(T, UnitAddCircle)) (hf : Equivariant f) :
    ∃ b : C(T, ℝ), (∀ x, b (antipode x) = b x) ∧ ∀ x,
      f x = character (windings f).1 (windings f).2 x + modOne (b x) := by
  obtain ⟨F, h⟩ := lift_exists f
  let m := (windings f).1
  let n := (windings f).2
  let g : C(V, ℝ) := F - linear m n
  have px : Periodic g e₁ := by
    intro z; change F (z + e₁) - _ = F z - _
    rw [period f F h e₁ proj_e₁]
    change F z + (m : ℝ) - ((m : ℝ) * (z.1+1) + (n : ℝ) * (z.2+0)) = _
    change _ = F z - ((m : ℝ) * z.1 + (n : ℝ) * z.2); ring
  have py : Periodic g e₂ := by
    intro z; change F (z + e₂) - _ = F z - _
    rw [period f F h e₂ proj_e₂]
    change F z + (n : ℝ) - ((m : ℝ) * (z.1+0) + (n : ℝ) * (z.2+1)) = _
    change _ = F z - ((m : ℝ) * z.1 + (n : ℝ) * z.2); ring
  have ph : Periodic g d := by
    intro z; have e := half_increment hf F h z
    change F (z+d) - F z = ((m : ℝ) + n)/2 at e
    change F (z+d) - ((m : ℝ)*(z.1+1/2) + (n : ℝ)*(z.2+1/2)) =
      F z - ((m : ℝ)*z.1 + (n : ℝ)*z.2); linarith
  have fiber {u v : V} (hu : project u = project v) : g u = g v := by
    have diff {x y : ℝ} (eq : modOne x = modOne y) : ∃ k : ℤ, (k : ℝ) = x-y :=
      ints (show modOne x - modOne y = 0 from sub_eq_zero.mpr eq)
    obtain ⟨a, ha⟩ := diff (congrArg Prod.fst hu)
    obtain ⟨b, hb⟩ := diff (congrArg Prod.snd hu)
    have eq : u = v + (a • e₁ + b • e₂) := by
      apply Prod.ext <;> simp [zsmul_eq_mul] at * <;> linarith
    rw [eq]; exact ((px.zsmul a).add_period (py.zsmul b)) v
  let p : C(V, T) := ⟨project, cproj⟩
  let b := (show IsQuotientMap p from qproj).lift g (fun _ _ eq ↦ fiber eq)
  have read (z : V) : b (project z) = g z := DFunLike.congr_fun
    ((show IsQuotientMap p from qproj).lift_comp g (fun _ _ eq ↦ fiber eq)) z
  refine ⟨b, ?_, ?_⟩
  · intro x; obtain ⟨z, rfl⟩ := qproj.surjective x
    rw [← proj_half, read, read]; exact ph z
  · intro x; obtain ⟨z, rfl⟩ := qproj.surjective x
    rw [read, ← proj_linear, ← h]
    change _ = modOne (linear m n z) + (modOne (F z) - modOne (linear m n z)); abel

/-- **Straightening an antipodal torus phase through antipodal phases.** If a circle
map on the two-torus carries simultaneous half-turns to half-turns, it is homotopic
to the character with its two coordinate winding numbers. Every time slice still
carries simultaneous half-turns to half-turns.

Source: Derived here for the torus question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38; the proof of Theorem 1.10, pp. 32–33, uses an odd
circle winding on the equator of a sphere, not this torus classification. -/
theorem straighten {f : C(T, UnitAddCircle)} (hf : Equivariant f) :
    ∃ H : f.Homotopy (character (windings f).1 (windings f).2),
      ∀ t : I, Equivariant (fun x ↦ H (t, x)) := by
  obtain ⟨b, inv, val⟩ := residual_lift f hf
  let g := character (windings f).1 (windings f).2
  have hg : Equivariant g := (character_equivariant_iff ..).mpr (odd_sum hf)
  refine ⟨{toFun := fun q ↦ g q.2 + modOne ((1-q.1.val)*b q.2)
           continuous_toFun := (g.continuous.comp continuous_snd).add
             ((AddCircle.continuous_mk' _).comp ((continuous_const.sub
               (continuous_subtype_val.comp continuous_fst)).mul
               (b.continuous.comp continuous_snd)))
           map_zero_left := fun x ↦ by simpa [g] using (val x).symm
           map_one_left := fun x ↦ by simp [g]}, ?_⟩
  intro t x; change g (antipode x) + modOne ((1-t.val)*b (antipode x)) = _
  rw [inv, hg]; change _ = (g x + modOne ((1-t.val)*b x)) + half; abel

private lemma windings_fixed {f g : C(T, UnitAddCircle)} (H : f.Homotopy g) :
    windings f = windings g := by
  obtain ⟨F, h⟩ := lift_exists f
  let K : C(I × V, UnitAddCircle) :=
    H.toContinuousMap.comp ((ContinuousMap.id I).prodMap ⟨project, cproj⟩)
  have hk (z : V) : K (0, z) = modOne (F z) := (H.apply_zero (project z)).trans (h z).symm
  let A := cov.liftHomotopy K F hk
  have ha (t : I) (z : V) : modOne (A (t, z)) = H (t, project z) :=
    congrFun (cov.liftHomotopy_lifts K F hk) (t, z)
  let G : C(V, ℝ) := ⟨fun z ↦ A (1, z), A.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg (z : V) : modOne (G z) = g (project z) := (ha 1 z).trans (H.apply_one _)
  have read (v : V) (hv : project v = 0) : w f v hv = w g v hv := by
    apply Int.cast_injective (α := ℝ); rw [calc_w f F h, calc_w g G hg]
    let D (t : I) := A (t, v) - A (t, 0)
    have cD : Continuous D := (A.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (A.continuous.comp (continuous_id.prodMk continuous_const))
    have eq (t : I) : modOne (D t) = 0 := by
      change modOne (A (t, v)) - modOne (A (t, 0)) = 0
      rw [ha, ha, hv, show project 0 = 0 from rfl, sub_self]
    have e := cov.const_of_comp cD (fun t u ↦ (eq t).trans (eq u).symm) 0 1
    change A (0, v) - A (0, 0) = G v - G 0 at e
    have e₀ (z : V) : A (0, z) = F z := cov.liftHomotopy_zero K F hk z
    simpa only [e₀] using e
  exact Prod.ext (read e₁ proj_e₁) (read e₂ proj_e₂)

/-- **Antipodal torus phases are classified by two winding numbers.**
On the period-one torus let $\tau(x,y)=(x+1/2,y+1/2)$. Two continuous circle maps
satisfying $u(\tau z)=u(z)+1/2$ admit a homotopy preserving this condition exactly
when their winding numbers agree on each positive coordinate circle.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38, and the winding argument of Theorem 1.10, pp. 32–33. -/
theorem homotopy_iff {f g : C(T, UnitAddCircle)} (hf : Equivariant f) (hg : Equivariant g) :
    (∃ H : f.Homotopy g, ∀ t : I, Equivariant (fun x ↦ H (t, x))) ↔ windings f = windings g := by
  refine ⟨fun ⟨H, _⟩ ↦ windings_fixed H, fun eq ↦ ?_⟩
  obtain ⟨A, hA⟩ := straighten hf
  obtain ⟨B, hB⟩ := straighten hg
  let a : f.HomotopyWith (character (windings g).1 (windings g).2) (fun u ↦ Equivariant u) :=
    { toHomotopy := A.cast rfl (by rw [eq]), prop' := hA }
  let b : g.HomotopyWith (character (windings g).1 (windings g).2) (fun u ↦ Equivariant u) :=
    { toHomotopy := B, prop' := hB }
  exact ⟨(a.trans b.symm).toHomotopy, (a.trans b.symm).prop⟩

private def angleCircle : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
private lemma half_image : angleCircle half = -1 := by
  rw [angleCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
  apply Subtype.ext
  rw [Circle.coe_exp]; change Complex.exp _ = -1
  convert Complex.exp_pi_mul_I using 2; push_cast; ring
private lemma add_half_image (x : UnitAddCircle) : angleCircle (x + half) = -angleCircle x := by
  simp only [angleCircle, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add] at *
  have h : AddCircle.toCircle half = -1 :=
    (AddCircle.homeomorphCircle_apply one_ne_zero half).symm.trans half_image
  rw [h]; simp
private lemma continuous_antipode : Continuous antipode := continuous_id.add continuous_const

abbrev Separates (f : T → ℂ) : Prop := ∀ x, f x ≠ f (antipode x)
private def ray (v : {z : ℂ // z ≠ 0}) : Circle :=
  ⟨NormedSpace.normalize v.val, mem_sphere_zero_iff_norm.mpr (norm_normalize v.property)⟩
private lemma cRay : Continuous ray :=
  ((continuous_subtype_val.norm.inv₀ fun z ↦ norm_ne_zero_iff.mpr z.property).smul
    continuous_subtype_val).subtype_mk _
private def direction (f : C(T, ℂ)) (hf : Separates f) : C(T, Circle) :=
  ⟨fun x ↦ ray ⟨f x - f (antipode x), sub_ne_zero.mpr (hf x)⟩, cRay.comp
    ((f.continuous.sub (f.continuous.comp continuous_antipode)).subtype_mk _)⟩
private lemma direction_neg (f : C(T, ℂ)) (hf : Separates f) (x : T) :
    direction f hf (antipode x) = -direction f hf x := by
  apply Subtype.ext
  change NormedSpace.normalize (f (antipode x) - f (antipode (antipode x))) =
    - NormedSpace.normalize (f x - f (antipode x))
  rw [antipode_twice, ← normalize_neg, neg_sub]

/-- **The direction of a separating planar observation.** If $f$ distinguishes every
pair $x,\tau x$ of simultaneous torus antipodes, take the unit direction of
$f(x)-f(\tau x)$ in period-one angular coordinates. The observation itself may vanish.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The proof of Theorem 1.10, pp. 32–33, uses the
normalized difference and odd equatorial winding for the sphere. -/
def phase (f : C(T, ℂ)) (hf : Separates f) : C(T, UnitAddCircle) :=
  ⟨fun x ↦ angleCircle.symm (direction f hf x),
    angleCircle.symm.continuous.comp (direction f hf).continuous⟩
theorem phase_equivariant (f : C(T, ℂ)) (hf : Separates f) : Equivariant (phase f hf) := by
  intro x; apply angleCircle.injective
  rw [add_half_image]; change angleCircle (angleCircle.symm _) = -angleCircle (angleCircle.symm _)
  simpa only [Homeomorph.apply_symm_apply] using direction_neg f hf x

def planar (u : C(T, UnitAddCircle)) : C(T, ℂ) :=
  ⟨fun x ↦ (angleCircle (u x)).val,
    continuous_subtype_val.comp (angleCircle.continuous.comp u.continuous)⟩
private lemma planar_neg {u : C(T, UnitAddCircle)} (h : Equivariant u) (x : T) :
    planar u (antipode x) = -planar u x := by
  exact congrArg Subtype.val ((congrArg angleCircle (h x)).trans (add_half_image _))

theorem planar_separates {u : C(T, UnitAddCircle)} (h : Equivariant u) : Separates (planar u) := by
  intro x eq; rw [planar_neg h] at eq
  have hh : planar u x = 0 := by linear_combination (norm := ring_nf) (1/2 : ℂ)*eq
  exact (angleCircle (u x)).coe_ne_zero hh

theorem phase_planar {u : C(T, UnitAddCircle)} (h : Equivariant u) :
    phase (planar u) (planar_separates h) = u := by
  ext x; apply angleCircle.injective
  change angleCircle (angleCircle.symm _) = _; rw [Homeomorph.apply_symm_apply]; apply Subtype.ext
  change NormedSpace.normalize (planar u x - planar u (antipode x)) = planar u x
  rw [planar_neg h, sub_neg_eq_add, ← two_smul ℝ, normalize_smul_of_pos (by norm_num : (0:ℝ)<2)]
  exact normalize_eq_self_of_norm_eq_one (Circle.norm_coe _)

private lemma planar_phase (f : C(T, ℂ)) (h : Separates f) (x : T) :
    planar (phase f h) x = NormedSpace.normalize (f x - f (antipode x)) := by
  exact congrArg Subtype.val (angleCircle.apply_symm_apply (direction f h x))

private lemma segment (t : I) {a b : ℂ} (h : a ≠ b) :
    (1-t.val) • a + t.val • NormedSpace.normalize (a-b) ≠
      (1-t.val) • b + t.val • (-NormedSpace.normalize (a-b)) := by
  intro he
  set c : ℝ := ‖a-b‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h))
  have e : ((1-t.val) + (t.val+t.val)*c) • (a-b) = (0 : ℂ) := by
    change (1-t.val) • a + t.val • (c • (a-b)) =
      (1-t.val) • b + t.val • (-(c • (a-b))) at he
    rw [add_smul, ← smul_smul, add_smul, smul_sub (1-t.val)]
    rw [smul_neg] at he; abel_nf at he ⊢; linear_combination he
  have pos : 0 < (1-t.val) + (t.val+t.val)*c := by
    by_cases ht : t.val = 0
    · simp [ht]
    · positivity [sub_nonneg.mpr t.property.2, lt_of_le_of_ne t.property.1 (Ne.symm ht)]
  exact (smul_ne_zero pos.ne' (sub_ne_zero.mpr h)) e

private def radial (f : C(T, ℂ)) (h : Separates f) : f.HomotopyWith (planar (phase f h))
    (fun z ↦ Separates z) where
  toFun q := (1-q.1.val) • f q.2 + q.1.val • planar (phase f h) q.2
  continuous_toFun := by fun_prop
  map_zero_left := by simp
  map_one_left := by simp
  prop' := by
    intro t x
    change (1-t.val) • f x + t.val • planar (phase f h) x ≠
      (1-t.val) • f (antipode x) + t.val • planar (phase f h) (antipode x)
    rw [planar_neg (phase_equivariant f h), planar_phase]; exact segment t (h x)

private def phaseH {f g : C(T, ℂ)} (H : f.HomotopyWith g (fun u ↦ Separates u))
    (hf : Separates f) (hg : Separates g) : (phase f hf).Homotopy (phase g hg) where
  toFun q := angleCircle.symm (ray ⟨H q - H (q.1, antipode q.2), sub_ne_zero.mpr (H.prop q.1 q.2)⟩)
  continuous_toFun := angleCircle.symm.continuous.comp (cRay.comp
    ((H.continuous.sub (H.continuous.comp
      (continuous_id.prodMap continuous_antipode))).subtype_mk _))
  map_zero_left := fun x ↦ by
    apply congrArg angleCircle.symm; apply congrArg ray; apply Subtype.ext; simp
  map_one_left := fun x ↦ by
    apply congrArg angleCircle.symm; apply congrArg ray; apply Subtype.ext; simp

private def planarH {u v : C(T, UnitAddCircle)} (H : u.Homotopy v)
    (h : ∀ t, Equivariant (fun x ↦ H (t, x))) :
    (planar u).HomotopyWith (planar v) (fun z ↦ Separates z) where
  toFun q := (angleCircle (H q)).val
  continuous_toFun := continuous_subtype_val.comp (angleCircle.continuous.comp H.continuous)
  map_zero_left := fun x ↦ congrArg (fun a ↦ (angleCircle a).val) (H.apply_zero x)
  map_one_left := fun x ↦ congrArg (fun a ↦ (angleCircle a).val) (H.apply_one x)
  prop' := fun t ↦ planar_separates (u := H.curry t) (h t)

/-- **Classifying separating plane maps on the antipodal two-torus.** For a plane
map separating every simultaneous antipodal pair, take the unit direction of the
nonzero difference at each pair. Two such plane maps are homotopic through maps that
still separate every pair if and only if the two winding numbers of their directions
agree. These are not winding numbers of the original plane maps about the origin.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The normalized difference is used for the sphere in
the proof of Theorem 1.10, pp. 32–33. -/
theorem separating_homotopy_iff (f g : C(T, ℂ)) (hf : Separates f) (hg : Separates g) :
    Nonempty (f.HomotopyWith g (fun u ↦ Separates u)) ↔
      windings (phase f hf) = windings (phase g hg) := by
  refine ⟨fun ⟨H⟩ ↦ windings_fixed (phaseH H hf hg), fun eq ↦ ?_⟩
  obtain ⟨H, h⟩ := (homotopy_iff (phase_equivariant f hf) (phase_equivariant g hg)).mpr eq
  exact ⟨((radial f hf).trans (planarH H h)).trans (radial g hg).symm⟩

/-- **Exactly the odd-sum winding pairs occur for planar separation.** Integers $m,n$
are the two windings of the difference direction of some continuous planar map separating
every pair of simultaneous torus antipodes if and only if $m+n$ is odd.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The proof of Theorem 1.10, pp. 32–33, uses the
normalized difference and odd equatorial winding for the sphere. -/
theorem realized_iff (m n : ℤ) :
    (∃ (f : C(T, ℂ)) (h : Separates f), windings (phase f h) = (m, n)) ↔ Odd (m+n) := by
  constructor
  · rintro ⟨f, h, e⟩; simpa only [e] using odd_sum (phase_equivariant f h)
  · intro ho; have h := (character_equivariant_iff m n).mpr ho
    exact ⟨_, planar_separates h,
      (congrArg windings (phase_planar h)).trans (windings_character m n)⟩

-- Sharp target dimension on the actual product of geometric circles.
/-- **Antipodal coincidence on the torus holds for the line but not the plane.** Every
continuous real function on the product of two unit circles identifies some pair
$(z,w)$ and $(-z,-w)$. There is a continuous map to the real plane that separates all
such pairs.

Source: The plane question is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The line case and the sharp comparison are derived here. -/
theorem sharp_dimension : (∀ f : C(Circle × Circle, ℝ), ∃ z, f z = f (-z.1, -z.2)) ∧
    ∃ f : C(Circle × Circle, ℝ × ℝ), ∀ z, f z ≠ f (-z.1, -z.2) := by
  constructor
  · intro f
    let s (z : Circle × Circle) := f z - f (-z.1, -z.2)
    have cs : Continuous s :=
      f.continuous.sub (f.continuous.comp (continuous_neg.prodMap continuous_neg))
    let x : Circle × Circle := (1, 1)
    have hn : s (-x.1, -x.2) = -s x := by simp [s]
    have hit : 0 ∈ range s := by
      rcases le_total (s x) 0 with h | h
      · exact intermediate_value_univ x (-x.1, -x.2) cs ⟨h, by rw [hn]; linarith⟩
      · exact intermediate_value_univ (-x.1, -x.2) x cs ⟨by rw [hn]; linarith, h⟩
    obtain ⟨z, e⟩ := hit; exact ⟨z, sub_eq_zero.mp e⟩
  · refine ⟨⟨fun z ↦ Complex.equivRealProdCLM (z.1 : ℂ), Complex.equivRealProdCLM.continuous.comp
        (continuous_subtype_val.comp continuous_fst)⟩, fun z h ↦ ?_⟩
    have e := Complex.equivRealProdCLM.injective h
    change (z.1 : ℂ) = -(z.1 : ℂ) at e
    apply z.1.coe_ne_zero; linear_combination (norm := ring_nf) (1/2 : ℂ)*e

@[simp] theorem antipode_apply (x : T) : antipode x = (x.1 + half, x.2 + half) := by rfl
@[simp] theorem character_apply (m n : ℤ) (x : T) : character m n x = m • x.1 + n • x.2 := by rfl

/-- **Measuring the two torus windings by real lifts.** Lift a torus-to-circle map
along the coordinate projection of the real plane. For any such lift $F$, the two
integer windings are $F(1,0)-F(0,0)$ and $F(0,1)-F(0,0)$. The normalization of
$F(0,0)$ does not affect the answer.

Source: Derived here from circle winding as a lifted endpoint displacement in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Theorem 1.7, pp. 29–31. -/
theorem windings_lift (f : C(T, UnitAddCircle)) (F : C(ℝ × ℝ, ℝ))
    (h : ∀ z, ((F z : ℝ) : UnitAddCircle) = f ((z.1 : UnitAddCircle), (z.2 : UnitAddCircle))) :
    ((windings f).1 : ℝ) = F (1, 0) - F 0 ∧ ((windings f).2 : ℝ) = F (0, 1) - F 0 :=
  ⟨calc_w f F h e₁ proj_e₁, calc_w f F h e₂ proj_e₂⟩

theorem windings_swap (f : C(T, UnitAddCircle)) :
    windings (f.comp ⟨Prod.swap, continuous_swap⟩) = (windings f).swap := by
  obtain ⟨F, h⟩ := lift_exists f
  let G := F.comp (⟨Prod.swap, continuous_swap⟩ : C(V, V))
  let g := f.comp (⟨Prod.swap, continuous_swap⟩ : C(T, T))
  have hg (z : V) : modOne (G z) = g (project z) := h z.swap
  apply Prod.ext <;> apply Int.cast_injective (α := ℝ)
  · exact (calc_w g G hg e₁ proj_e₁).trans (calc_w f F h e₂ proj_e₂).symm
  · exact (calc_w g G hg e₂ proj_e₂).trans (calc_w f F h e₁ proj_e₁).symm

@[simp] theorem planar_apply (u : C(T, UnitAddCircle)) (x : T) :
    planar u x = ((u x).toCircle : ℂ) := congrArg Subtype.val (AddCircle.homeomorphCircle_apply _ _)

theorem phase_direction (f : C(T, ℂ)) (h : Separates f) (x : T) :
    (((phase f h x).toCircle : Circle) : ℂ) = NormedSpace.normalize (f x - f (antipode x)) :=
  (planar_apply (phase f h) x).symm.trans (planar_phase f h x)

def geometric : T ≃ₜ Circle × Circle := angleCircle.prodCongr angleCircle

/-- **Simultaneous torus half-turns are simultaneous geometric antipodes.**
In period-one coordinates the map $(x,y)\mapsto(e^{2\pi i x},e^{2\pi i y})$ identifies
the two-torus with the product of unit circles. Translating by $(1/2,1/2)$ corresponds
to negating both circle points, not to complex conjugation.

Source: The geometric action is the one posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 8, p. 38. The coordinate comparison is derived here. -/
@[simp] theorem geometric_antipode (x : T) : geometric (antipode x) =
    (-(geometric x).1, -(geometric x).2) := Prod.ext (add_half_image _) (add_half_image _)

end TorusAntipodes
