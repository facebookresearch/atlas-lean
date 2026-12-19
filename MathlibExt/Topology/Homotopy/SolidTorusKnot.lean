/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Circle-valued extensions from a knot in a solid torus

The longitude is the first coordinate of `UnitAddCircle × D`. A real phase corrects a map
of the correct longitudinal degree to one with exactly the prescribed values on the knot.
Tietze extension is applied only to real-valued functions, not to circle-valued functions.
-/

public noncomputable section

open Topology Set Function ContinuousMap
open scoped unitInterval

namespace SolidTorusKnot

local notation "𝕋" => UnitAddCircle
private abbrev π : C(ℝ, 𝕋) := ⟨(↑), continuous_quotient_mk'⟩

/- The positive generator is based at zero but its image is based at the actual value of `f`. -/
def winding (f : C(𝕋, 𝕋)) : ℤ :=
  AddCircle.windingNumber (.of (.mk ((AddCircle.zsmulLoop 1 0 1).map f.continuous)))

private lemma winding_lift (f : C(𝕋, 𝕋)) (l : C(I, ℝ))
    (hl : ∀ t : I, π (l t) = f (π t)) : (winding f : ℝ) = l 1 - l 0 := by
  have eq : (↑) ∘ l = (AddCircle.zsmulLoop 1 0 1).map f.continuous := by
    funext t; rw [Function.comp_apply]; exact (hl t).trans (by simp [AddCircle.zsmulLoop, π])
  simpa [winding] using AddCircle.windingNumber_eq_div _ l eq

private lemma compute (f : C(𝕋, 𝕋)) (k : ℤ) (u : C(𝕋, ℝ))
    (h : ∀ x, f x = k • x + π (u x)) : winding f = k := by
  let l : C(I, ℝ) := ⟨fun t ↦ k • (t : ℝ) + u (π t), by fun_prop⟩
  have e := winding_lift f l fun t ↦ by
    rw [h]; change (↑(k • (t : ℝ) + u (π t)) : 𝕋) = _
    rw [AddCircle.coe_add, AddCircle.coe_zsmul]; rfl
  have h1 : π 1 = 0 := AddCircle.coe_period 1
  have h0 : π 0 = 0 := rfl
  change (winding f : ℝ) = (k • (1 : ℝ) + u (π 1)) - (k • (0 : ℝ) + u (π 0)) at e
  simpa [h1, h0] using e

private lemma decompose (f : C(𝕋, 𝕋)) :
    ∃ u : C(𝕋, ℝ), ∀ x, f x = winding f • x + π (u x) := by
  let F := f.comp π
  let a := (AddCircle.equivIco 1 0 (F 0)).val
  have ha : π a = F 0 := AddCircle.coe_equivIco ..
  obtain ⟨L, ⟨_, hL⟩, _⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    F 0 a ha
  have lifts (r : ℝ) : π (L r) = f (π r) := congrFun hL r
  have deg := winding_lift f ⟨fun t ↦ L (t : ℝ), by fun_prop⟩ (fun t ↦ lifts t)
  let B : C(ℝ, ℝ) := ⟨fun r ↦ L r - winding f • r, by fun_prop⟩
  change (winding f : ℝ) = L 1 - L 0 at deg
  have seam : B 0 = B 1 := by
    simp [B]; linarith
  refine ⟨⟨AddCircle.liftIco 1 0 B,
    AddCircle.liftIco_zero_continuous seam B.continuous.continuousOn⟩,
    fun x ↦ ?_⟩
  let r := AddCircle.equivIco 1 0 x
  have hr : π (r : ℝ) = x := AddCircle.coe_equivIco ..
  rw [← hr]; change f (π (r : ℝ)) = _ + π (AddCircle.liftIco 1 0 B (π (r : ℝ)))
  erw [AddCircle.liftIco_zero_coe_apply (f := (B : ℝ → ℝ)) (by simpa using r.property)]
  rw [← lifts]
  change (↑(L r) : 𝕋) = _ + ↑(L r - winding f • (r : ℝ))
  rw [AddCircle.coe_sub, AddCircle.coe_zsmul]; change _ = (winding f • ((r : ℝ) : 𝕋)) + _; abel

@[simp] theorem winding_id : winding (ContinuousMap.id 𝕋) = 1 :=
  compute _ 1 0 fun _ ↦ by simp [π]

variable {D : Type*} [TopologicalSpace D]

def core (y : D) : C(𝕋, 𝕋 × D) := (ContinuousMap.id _).prodMk (.const _ y)

private lemma ambient [ContractibleSpace D] (F : C(𝕋 × D, 𝕋)) :
    ∃ (k : ℤ) (v : C(𝕋 × D, ℝ)), ∀ z, F z = k • z.1 + π (v z) := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic D
  let g := F.comp (core c)
  obtain ⟨u, hu⟩ := decompose g
  let k := winding g
  let M : C(I × (𝕋 × D), 𝕋) :=
    ⟨fun q ↦ F (q.2.1, H.symm (q.1, q.2.2)) - k • q.2.1, by fun_prop⟩
  have h₀ (z : 𝕋 × D) : M (0, z) = π ((u.comp .fst) z) := by
    change F (_, H.symm (0, _)) - _ = _; rw [H.symm.apply_zero]
    exact sub_eq_iff_eq_add'.mpr (hu z.1)
  let L := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy M (u.comp .fst) h₀
  -- Move the phase on the core across the contraction by homotopy lifting.
  refine ⟨k, L.curry 1, fun z ↦ ?_⟩
  have eq := congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts M _ h₀) (1, z)
  change π (L (1, z)) = F (_, H.symm (1, _)) - k • z.1 at eq
  rw [H.symm.apply_one] at eq; exact (eq_sub_iff_add_eq'.mp eq).symm

variable (i : C(𝕋, 𝕋 × D)) (f : C(𝕋, 𝕋))

private lemma core_winding {F : C(𝕋 × D, 𝕋)} {k : ℤ} {v : C(𝕋 × D, ℝ)}
    (hv : ∀ z, F z = k • z.1 + π (v z)) (c : D) : winding (F.comp (core c)) = k :=
  compute _ k (v.comp (core c)) fun x ↦ hv (x, c)

/-- **A prescribed core degree multiplies the winding of a knot on restriction.**
Let the circle be closed-embedded in a normal product of a circle with a contractible
space. Fix a copy of the core circle. An extension of the specified data with degree $k$
on this core exists precisely when the prescribed degree is $k$ times the longitudinal
winding of the knot. This includes negative and zero windings.

Source: The solid-torus nonretraction problem is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39. The prescribed-degree extension test is derived here;
§1.1, Theorem 1.7, pp. 29–31, identifies winding by lifting the generating loop. -/
theorem extension_degree [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i)
    (c : D) (k : ℤ) : (∃ F : C(𝕋 × D, 𝕋), F.comp i = f ∧ winding (F.comp (core c)) = k) ↔
      winding f = k * winding (ContinuousMap.fst.comp i) := by
  let l := ContinuousMap.fst.comp i
  obtain ⟨u, hu⟩ := decompose l
  constructor
  · rintro ⟨F, rfl, rfl⟩; obtain ⟨k, v, hv⟩ := ambient F
    rw [core_winding hv]; apply compute _ _ ((k • u) + v.comp i); intro x
    change F (i x) = _; rw [hv]; change k • l x + _ = _; rw [hu, smul_add, smul_smul]
    change _ = _ + (↑(k • u x + v (i x)) : 𝕋); rw [AddCircle.coe_add, AddCircle.coe_zsmul]
    exact add_assoc ..
  · intro hk; obtain ⟨v, hv⟩ := decompose f
    obtain ⟨V, hV⟩ := (v - k • u).exists_extension hi
    let F : C(𝕋 × D, 𝕋) := (k • ContinuousMap.fst) + π.comp V
    refine ⟨F, ?_, core_winding (v := V) (fun _ ↦ rfl) c⟩; ext x
    have eq : V (i x) = v x - k • u x := DFunLike.congr_fun hV x
    change k • l x + π (V (i x)) = f x
    rw [hv, eq, hu, smul_add, smul_smul, hk]
    rw [show π (v x - k • u x) = π (v x) - k • π (u x) by
      change (↑(v x - k • u x) : 𝕋) = _; rw [AddCircle.coe_sub, AddCircle.coe_zsmul]; rfl]; abel

/-- **A circle map on a solid-torus knot extends when its degree is divisible by the winding.**
Suppose the embedded circle has longitudinal winding $d$. A specified map on that circle of
degree $m$ extends continuously to the whole solid torus exactly when $d$ divides $m$.
Extension means equality on the circle, not just homotopy there. More generally the disk can
be replaced by any contractible factor when the product is normal and the embedding closed.
For $d=0$ precisely the degree-zero maps extend.

Source: The nonretraction obstruction motivating this criterion is posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.1, Exercise 16(c), p. 39. The divisibility criterion and its converse
are derived here, without a claim identifying the circle in the illustration. -/
theorem extends_iff [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i) :
    (∃ F : C(𝕋 × D, 𝕋), F.comp i = f) ↔ winding (ContinuousMap.fst.comp i) ∣ winding f := by
  obtain ⟨c, _⟩ := id_nullhomotopic D
  constructor
  · rintro ⟨F, rfl⟩; refine ⟨winding (F.comp (core c)), ?_⟩
    rw [mul_comm]; exact (extension_degree i _ hi c _).mp ⟨F, rfl, rfl⟩
  · rintro ⟨k, hk⟩; obtain ⟨F, hF, _⟩ := (extension_degree i f hi c k).mpr (hk.trans (mul_comm ..))
    exact ⟨F, hF⟩

/-- **An embedded circle is a retract of a solid torus precisely at unit winding.**
For a closed-embedded parametrized circle in the product of a circle and a contractible
factor, with normal ambient space, there exists a continuous retraction onto its actual
image if and only if the winding in the circle factor is $1$ or $-1$. The converse is
strict: the retraction fixes each point of the knot. No local flatness is required.

Source: The nonretraction question for a particular circle in a solid torus is posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §1.1, Exercise 16(c), p. 39. The unit-winding characterization is
derived here. It does not assert an isotopy class or a parametrization of the pictured knot. -/
theorem retract_iff [ContractibleSpace D] [NormalSpace (𝕋 × D)] (hi : IsClosedEmbedding i) :
    (∃ r : C(𝕋 × D, range i), ∀ x : range i, r x.val = x) ↔
      IsUnit (winding (ContinuousMap.fst.comp i)) := by
  let e := hi.isEmbedding.toHomeomorph
  rw [isUnit_iff_dvd_one, ← winding_id, ← extends_iff i _ hi]
  constructor
  · rintro ⟨r, hr⟩; refine ⟨(e.symm : C(_, _)).comp r, ?_⟩; ext x
    change e.symm (r (i x)) = x; exact (congrArg e.symm (hr (e x))).trans (e.symm_apply_apply x)
  · rintro ⟨F, hF⟩; refine ⟨(e : C(_, _)).comp F, ?_⟩
    rintro ⟨_, x, rfl⟩; exact congrArg e (DFunLike.congr_fun hF x)

private lemma winding_homotopic {f g : C(𝕋, 𝕋)} (H : f.Homotopy g) : winding f = winding g := by
  obtain ⟨u, hu⟩ := decompose f
  let M := H.toContinuousMap - f.comp .snd
  have h₀ (x : 𝕋) : M (0, x) = π (0 : ℝ) := by
    change H (0, x) - f x = 0; simp
  let K := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy M (.const _ (0 : ℝ)) h₀
  apply Eq.symm; apply compute _ _ (u + K.curry 1); intro x
  have eq := congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftHomotopy_lifts M
    (.const _ (0 : ℝ)) h₀) (1, x)
  change π (K (1, x)) = H (1, x) - f x at eq
  rw [H.apply_one] at eq; rw [← sub_add_cancel (g x) (f x), ← eq, hu]
  change _ = _ + (↑(u x + K (1, x)) : 𝕋); rw [AddCircle.coe_add]; change _ = _ + (π _ + π _); abel

/-- **The core degree classifies extensions up to homotopy fixed on the knot.**
Two circle-valued maps on a solid torus that agree on a parametrized circle are homotopic
while fixing those values exactly when their degrees on the core circle agree. This remains
true with an arbitrary contractible factor, without assuming the circle map is an embedding:
the difference of the two real phases is constant on its connected image.

Source: Derived for the extension problem motivated by the nonretraction posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's
online edition, §1.1, Exercise 16(c), p. 39. The relative classification is not stated there. -/
theorem relative_iff [ContractibleSpace D] (F G : C(𝕋 × D, 𝕋)) (h : F.comp i = G.comp i) (c : D) :
    F.HomotopicRel G (range i) ↔ winding (F.comp (core c)) = winding (G.comp (core c)) := by
  constructor
  · rintro ⟨H⟩; exact winding_homotopic (H.toHomotopy.compContinuousMap (core c))
  · obtain ⟨k, u, hu⟩ := ambient F; obtain ⟨m, v, hv⟩ := ambient G
    rw [core_winding hu, core_winding hv]; rintro rfl
    let w : C(𝕋 × D, ℝ) := v - u
    have lift (z : 𝕋 × D) : π (w z) = G z - F z := by
      rw [hu, hv]; change (↑(v z - u z) : 𝕋) = _; rw [AddCircle.coe_sub]; abel
    have onKnot (x : 𝕋) : π (w (i x)) = 0 := by
      rw [lift]; exact sub_eq_zero.mpr (DFunLike.congr_fun h x).symm
    have fixed (x : 𝕋) : w (i x) = w (i 0) := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp
      (w.continuous.comp i.continuous) (fun a b ↦ (onKnot a).trans (onKnot b).symm) x 0
    let a := w (i 0)
    let H : C(I × (𝕋 × D), 𝕋) := F.comp .snd + π.comp
      ⟨fun q ↦ (q.1 : ℝ) * (w q.2 - a), by fun_prop⟩
    refine ⟨⟨⟨H, fun z ↦ ?_, fun z ↦ ?_⟩, ?_⟩⟩
    · change F z + π (0 * _) = F z; simp [π]
    · change F z + π (1 * (w z - a)) = G z
      rw [one_mul]; change _ + (↑(w z - a) : 𝕋) = _
      rw [AddCircle.coe_sub]; change _ + (π (w z) - π (w (i 0))) = _
      rw [onKnot, sub_zero, lift]; abel
    · rintro t _ ⟨x, rfl⟩; change F _ + π ((t : ℝ) * (w (i x) - w (i 0))) = _
      rw [fixed]; simp [π]

local notation "𝔻" => Metric.closedBall (0 : ℂ) 1

/-- **A knot in the solid torus is a retract exactly at longitudinal winding plus or minus one.**
In the ordinary solid torus, the product of the circle with the closed complex unit disk,
every continuous injective parametrization of a circle has closed image. That image admits
a continuous retraction exactly when the degree of the first coordinate is $1$ or $-1$.
This tests the actual image, without choosing tubular coordinates around the knot.

Source: The nonretraction example is posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39. The converse for every embedded circle is derived here. -/
theorem disk_retract (j : C(𝕋, 𝕋 × 𝔻)) (hj : Injective j) :
    (∃ r : C(𝕋 × 𝔻, range j), ∀ x : range j, r x.val = x) ↔
      winding (ContinuousMap.fst.comp j) = 1 ∨ winding (ContinuousMap.fst.comp j) = -1 := by
  let _ : ContractibleSpace 𝔻 := Metric.contractibleSpace_closedBall (by norm_num)
  rw [retract_iff _ (j.continuous.isClosedEmbedding hj), Int.isUnit_iff]

/-- **Every integer occurs as the winding of an embedded circle in the solid torus.**
On the boundary take the curve with longitude $d t$ and meridian $t$. Its second coordinate
never identifies distinct parameters, even when $d=0$. It is closed-embedded, and has a
strict retraction from the whole solid torus precisely for $d=1$ or $d=-1$.

Source: Derived examples for the nonretraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §1.1, Exercise 16(c), p. 39; compare the torus slope parametrizations in §1.2,
Example 1.24, p. 47. No member of this family is asserted to be the pictured knot. -/
def cable (d : ℤ) : C(𝕋, 𝕋 × 𝔻) :=
  let rim := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  (d • ContinuousMap.id 𝕋).prodMk
    ⟨fun x ↦ ⟨((rim x : Circle) : ℂ), by simp [Metric.mem_closedBall, Circle.norm_coe]⟩,
      (by fun_prop)⟩

theorem cable_closed (d : ℤ) : IsClosedEmbedding (cable d) := by
  apply (cable d).continuous.isClosedEmbedding; intro x y h
  apply (AddCircle.homeomorphCircle one_ne_zero).injective
  exact Subtype.ext (congrArg (fun z ↦ z.2.val) h)

@[simp] theorem cable_winding (d : ℤ) : winding (ContinuousMap.fst.comp (cable d)) = d :=
  compute _ d 0 fun _ ↦ by simp [cable, π]

theorem cable_retract (d : ℤ) : (∃ r : C(𝕋 × 𝔻, range (cable d)),
    ∀ x : range (cable d), r x.val = x) ↔ d = 1 ∨ d = -1 := by
  simpa only [cable_winding] using disk_retract (cable d) (cable_closed d).injective

end SolidTorusKnot
