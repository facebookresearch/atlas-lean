/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Category.TopCat.MappingCone
public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import MathlibExt.Topology.Homotopy.Cofibration
import Mathlib.Topology.Order.ProjIcc

/-!
# Relative lifts to a homotopy fiber and their mapping-cone obstruction

Given $A\to W\to X\to K$, the lift on $A$ includes a prescribed path from each
composite value to a fixed point of $K$. It is the entire family of paths, not just
their endpoint values, that an extension has to preserve.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, Proposition 4.72 and its proof, printed p. 417. We treat the
  geometric obstruction before the comparison with cohomology.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory ContinuousMap
universe u
namespace TopCat.RelativeLift
variable {A W X K : TopCat.{u}} (i : A ⟶ W) (f : W ⟶ X) (k : X ⟶ K) (b : K)

-- The two components and the compact-open path determine a map into the pullback.
private def assemble {T : TopCat.{u}} (g : T ⟶ X) (q : T ⟶ pathObject K)
    (h₀ : q ≫ pathEvalZero K = g ≫ k) (h₁ : q ≫ pathEvalOne K = TopCat.const b) :
    T ⟶ homotopyFiber k b :=
  pullback.lift (Limits.prod.lift g (isTerminalPUnit.from T)) q (by
    apply Limits.prod.hom_ext
    · simpa [pathEndpoints] using h₀.symm
    · have e : isTerminalPUnit.from T ≫ (TopCat.const b : TopCat.of PUnit ⟶ K) =
          q ≫ pathEvalOne K := h₁.symm
      simpa [pathEndpoints] using e)

private theorem assemble_total {T : TopCat.{u}} (g : T ⟶ X) (q : T ⟶ pathObject K) (h₀ h₁) :
    assemble k b g q h₀ h₁ ≫ homotopyFiberToTotal k b = g := by
  simp [assemble, homotopyFiberToTotal, homotopyPullbackLeft]

private theorem fiber_ext {T : TopCat.{u}} {g h : T ⟶ homotopyFiber k b}
    (e : g ≫ homotopyFiberToTotal k b = h ≫ homotopyFiberToTotal k b)
    (q : g ≫ homotopyFiberPath k b = h ≫ homotopyFiberPath k b) : g = h :=
  homotopyPullback_hom_ext e (isTerminalPUnit.hom_ext _ _) q

private def coneOfPath {T : TopCat.{u}} (q : T ⟶ pathObject K)
    (h₁ : q ≫ pathEvalOne K = TopCat.const b) : cone T ⟶ K :=
  pushout.desc (TopCat.ofHom ⟨fun z ↦ q z.1 z.2,
    continuous_eval.comp ((q.hom.continuous.comp continuous_fst).prodMk continuous_snd)⟩)
    (TopCat.const b) (by ext t; exact ConcreteCategory.congr_hom h₁ t)

private def pathsOfCone {T : TopCat.{u}} (g : cone T ⟶ K) : T ⟶ pathObject K :=
  TopCat.ofHom (show C(T × TopCat.I, K) from (coneCylinder T ≫ g).hom).curry

private theorem coneOfPath_base {T : TopCat.{u}} (q : T ⟶ pathObject K) (h₁) :
    coneBase T ≫ coneOfPath b q h₁ = q ≫ pathEvalZero K := by
  simp [coneBase, coneOfPath]; rfl

private theorem coneOfPath_apex {T : TopCat.{u}} (q : T ⟶ pathObject K) (h₁) :
    conePoint T ≫ coneOfPath b q h₁ = TopCat.const b := pushout.inr_desc _ _ _

private theorem coneOfPath_cylinder {T : TopCat.{u}} (q : T ⟶ pathObject K) (h₁) (x : T)
    (t : TopCat.I.{u}) : coneOfPath b q h₁ (coneCylinder T (x, t)) = q x t :=
  by
    have h : coneCylinder T ≫ coneOfPath b q h₁ = _ := pushout.inl_desc _ _ _
    exact ConcreteCategory.congr_hom h (x, t)

private theorem endPath {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) :
    (l ≫ homotopyFiberPath k b) ≫ pathEvalOne K = TopCat.const b := by
  rw [Category.assoc, homotopyPullbackPath_evalOne]; rfl

private theorem startPath {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) :
    (l ≫ homotopyFiberPath k b) ≫ pathEvalZero K = (l ≫ homotopyFiberToTotal k b) ≫ k := by
  simp only [Category.assoc, homotopyPullbackPath_evalZero, homotopyFiberToTotal,
    homotopyPullbackLeft, homotopyFiberPath]

/-- **The cone map carried by a lift to a homotopy fiber.** For $k:X\to K$, $b\in K$ and
$l:T\to\operatorname{hofib}_b(k)$, the given paths determine a map $CT\to K$. Its base
value at $t$ is $k$ applied to the underlying point of $l(t)$, its apex maps to $b$,
and its value at height $s$ is the given path evaluated at $s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.72, p. 417, for the cone map of a prescribed
nullhomotopy. The formulation for any target and homotopy fiber is derived here. -/
def coneMapOfLift {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) : cone T ⟶ K :=
  coneOfPath b (l ≫ homotopyFiberPath k b) (endPath k b _)

@[reassoc] theorem base_coneMapOfLift {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) :
    coneBase T ≫ coneMapOfLift k b l = (l ≫ homotopyFiberToTotal k b) ≫ k :=
  (coneOfPath_base ..).trans (startPath ..)

@[reassoc] theorem apex_coneMapOfLift {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) :
    conePoint T ≫ coneMapOfLift k b l = TopCat.const b := coneOfPath_apex ..

theorem coneMapOfLift_eval {T : TopCat.{u}} (l : T ⟶ homotopyFiber k b) (x : T) (t : TopCat.I) :
    coneMapOfLift k b l (coneCylinder T (x, t)) = homotopyFiberPath k b (l x) t :=
  coneOfPath_cylinder ..

/-- **The relative lift obstruction as a map on the mapping cone.** Given
$i:A\to W$, $f:W\to X$, $k:X\to K$, a point $b\in K$, and a lift of $fi$ to the
homotopy fiber of $k$ at $b$, the obstruction map $W\cup_i CA\to K$ restricts to $kf$
on $W$ and to the prescribed path family on $CA$. Its apex value is $b$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.72, p. 417, for a principal stage of a Postnikov
tower. The mapping-cone representative for arbitrary attaching maps and targets is
derived here. -/
def obstruction (l : A ⟶ homotopyFiber k b) (hl : l ≫ homotopyFiberToTotal k b = i ≫ f) :
    mappingCone (Arrow.mk i) ⟶ K :=
  pushout.desc (f ≫ k) (coneMapOfLift k b l) (by rw [base_coneMapOfLift, hl, Category.assoc]; rfl)

@[reassoc] theorem obstruction_base (l : A ⟶ homotopyFiber k b) (hl) :
    pushout.inl i (coneBase A) ≫ obstruction i f k b l hl = f ≫ k := pushout.inl_desc _ _ _

@[reassoc] theorem obstruction_cone (l : A ⟶ homotopyFiber k b) (hl) :
    pushout.inr i (coneBase A) ≫ obstruction i f k b l hl = coneMapOfLift k b l :=
  pushout.inr_desc _ _ _

/-- **The comparison from the mapping cone to the cone of the ambient space.** For
$i:A\to W$ the map $W\cup_i CA\to CW$ is the base inclusion on $W$ and the induced
cone map on $CA$. It is defined for every continuous map, not only for inclusions.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.72, p. 417, for a subcomplex inclusion.
The comparison for arbitrary attaching maps is defined here. -/
def comparison : mappingCone (Arrow.mk i) ⟶ cone W :=
  pushout.desc (coneBase W) (coneMap i) (coneBase_naturality i).symm

local notation "J" => unitInterval
private def clip (x : ℝ) : J := Set.projIcc 0 1 zero_le_one x
private theorem clip_val (x : J) : clip x.val = x := Set.projIcc_val zero_le_one x
private theorem clip_low {x : ℝ} (h : x ≤ 0) : clip x = 0 := Set.projIcc_of_le_left zero_le_one h
private theorem clip_high {x : ℝ} (h : 1 ≤ x) : clip x = 1 := Set.projIcc_of_right_le zero_le_one h
private theorem clip_cont : Continuous clip := continuous_projIcc (h := zero_le_one)
-- Coordinates of the three-side detour: bottom, far side, then top.
private def u : C(J, J) := ⟨fun t ↦ clip (min (3 * t.val) (3 * (1 - t.val))), by
  apply clip_cont.comp; fun_prop⟩
private def v : C(J, J) := ⟨fun t ↦ clip (3 * t.val - 1), by apply clip_cont.comp; fun_prop⟩
private theorem edge_left (t : J) (ht : t.val ≤ 1 / 2) : v t = 0 ∨ u t = 1 := by
  by_cases h : 3 * t.val ≤ 1
  · exact Or.inl (clip_low (by linarith))
  · exact Or.inr (clip_high (le_min (by linarith) (by linarith)))
private theorem edge_right (t : J) (ht : 1 / 2 ≤ t.val) : v t = 1 ∨ u t = 1 := by
  by_cases h : 2 ≤ 3 * t.val
  · exact Or.inl (clip_high (by linarith))
  · exact Or.inr (clip_high (le_min (by linarith) (by linarith)))
private def clock : C(J, J) := ⟨fun t ↦ ⟨max (u t).val |(v t).val - t.val|,
  le_max_of_le_left (u t).2.1, max_le (u t).2.2 (abs_le.mpr ⟨by linarith [(v t).2.1, t.2.2],
    by linarith [(v t).2.2, t.2.1]⟩)⟩, by fun_prop⟩
-- Move back towards the straight side at speed at most one in each coordinate.
private def retreat : C(J × J, J × J) := ⟨fun z ↦
  (clip ((u z.2).val - z.1.val),
    clip (max ((v z.2).val - z.1.val) (min ((v z.2).val + z.1.val) z.2.val))),
  (clip_cont.comp (by fun_prop)).prodMk (clip_cont.comp (by fun_prop))⟩
private theorem retreat_start (t : J) : retreat (0, t) = (u t, v t) := by
  change (clip (_ - (0 : ℝ)), clip (max (_ - (0 : ℝ)) (min (_ + (0 : ℝ)) _))) = _
  simp [clip_val]
private theorem retreat_finish (t : J) : retreat (clock t, t) = (0, t) := by
  have a : (u t).val ≤ (clock t).val := le_max_left ..
  have b : |(v t).val - t.val| ≤ (clock t).val := le_max_right ..
  have hh := abs_le.mp b
  change (clip (_ - _), clip (max (_ - _) (min (_ + _) _))) = _
  rw [clip_low (by linarith), min_eq_right (by linarith), max_eq_right (by linarith), clip_val]
private theorem end_times : (u 0, clock 0) = (0, 0) ∧ (u 1, clock 1) = (0, 0) := by
  have h₀ : u 0 = 0 := clip_low (by norm_num)
  have h₁ : u 1 = 0 := clip_low (by norm_num)
  have v₀ : v 0 = 0 := clip_low (by norm_num)
  have v₁ : v 1 = 1 := clip_high (by norm_num)
  have c₀ : clock 0 = 0 := Subtype.ext (by simp [clock, h₀, v₀])
  have c₁ : clock 1 = 0 := Subtype.ext (by simp [clock, h₁, v₁])
  simp [h₀, h₁, c₀, c₁]

-- Fill in the fourth side of a square. The top path at time one is constant, so
-- the two halves of the three-side path meet even if the target is not Hausdorff.
private theorem fill {W : Type u} [TopologicalSpace W] {S : Set W}
    (hep : S.HasHomotopyExtensionProperty.{u, u}) (F : C(J × W, K)) (G : C(J, K)) (c : K)
    (hF : ∀ w, F (1, w) = c) (hG : G 1 = c) (H : C((J × J) × S, K))
    (h₀ : ∀ t a, H ((t, 0), a) = F (t, a.val)) (h₁ : ∀ t a, H ((t, 1), a) = G t)
    (h₂ : ∀ t a, H ((1, t), a) = c) :
    ∃ P : C(W, C(J, K)), (∀ w, P w 0 = F (0, w)) ∧ (∀ w, P w 1 = G 0) ∧
      ∀ a : S, ∀ t, P a.val t = H ((0, t), a) := by
  let U : C(W × J, K) := ⟨fun z ↦ if z.2.val ≤ 1 / 2 then F (u z.2, z.1) else G (u z.2), by
    apply Continuous.if_le
    · exact F.continuous.comp ((u.continuous.comp continuous_snd).prodMk continuous_fst)
    · exact G.continuous.comp (u.continuous.comp continuous_snd)
    · fun_prop
    · fun_prop
    · intro z hz; have e : u z.2 = 1 := clip_high (le_min (by linarith) (by linarith))
      rw [e, hF, hG]⟩
  let V : C((J × S) × J, K) := H.comp ⟨fun z ↦ (retreat (z.1.1, z.2), z.1.2), by fun_prop⟩
  obtain ⟨L, hi, hl⟩ := hep C(J, K) U.curry V.curry (by
    intro a; ext t; change H (retreat (0, t), a) = U (a.val, t); rw [retreat_start]
    dsimp only [U, ContinuousMap.coe_mk]; split
    · rename_i ht; obtain e | e := edge_left t ht
      · rw [e, h₀]
      · rw [e, h₂, hF]
    · rename_i ht; obtain e | e := edge_right t (le_of_not_ge ht)
      · rw [e, h₁]
      · rw [e, h₂, hG])
  let P : C(W × J, K) := ⟨fun z ↦ L (clock z.2, z.1) z.2,
    continuous_eval.comp ((L.continuous.comp ((clock.continuous.comp continuous_snd).prodMk
      continuous_fst)).prodMk continuous_snd)⟩
  refine ⟨P.curry, fun w ↦ ?_, fun w ↦ ?_, fun a t ↦ ?_⟩
  · change L (clock 0, w) 0 = _; rw [show clock 0 = 0 from congrArg Prod.snd end_times.1, hi]
    change (if (0 : ℝ) ≤ 1 / 2 then F (u 0, w) else _) = _
    rw [ite_eq_left (by norm_num), show u 0 = 0 from congrArg Prod.fst end_times.1]
  · change L (clock 1, w) 1 = _; rw [show clock 1 = 0 from congrArg Prod.snd end_times.2, hi]
    change (if (1 : ℝ) ≤ 1 / 2 then _ else G (u 1)) = _
    rw [ite_eq_right (by norm_num), show u 1 = 0 from congrArg Prod.fst end_times.2]
  · change L (clock t, a.val) t = _; rw [hl]
    change H (retreat (clock t, t), a) = _; rw [retreat_finish]

private theorem cone_ext {T : TopCat.{u}} {g h : cone T ⟶ K}
    (hc : ∀ x : T, ∀ t : TopCat.I, g (coneCylinder T (x, t)) = h (coneCylinder T (x, t)))
    (hv : conePoint T ≫ g = conePoint T ≫ h) : g = h := by
  apply pushout.hom_ext _ hv
  ext ⟨x, t⟩; exact hc x t

private theorem lift_natural {l : W ⟶ homotopyFiber k b} :
    coneMap i ≫ coneMapOfLift k b l = coneMapOfLift k b (i ≫ l) := by
  apply cone_ext
  · intro a t; change coneMapOfLift k b l (coneMap i (coneCylinder A (a, t))) = _
    exact (congrArg (coneMapOfLift k b l) (coneMap_coneCylinder_apply i (a, t))).trans
      ((coneMapOfLift_eval k b l (i a) t).trans (coneMapOfLift_eval k b (i ≫ l) a t).symm)
  · rw [← Category.assoc, conePoint_naturality, apex_coneMapOfLift, apex_coneMapOfLift]

/-- **Naturality of the mapping-cone obstruction under maps of pairs.** Suppose maps
$A'\to A$ and $W'\to W$ intertwine $i':A'\to W'$ and $i:A\to W$. For $f:W\to X$,
$k:X\to K$, $b\in K$ and a lift of $fi$ to the homotopy fiber of $k$ at $b$, restrict
these data to $A'$ and $W'$. Their obstruction map is the original obstruction map
composed with the induced map $W'\cup_{i'}CA'\to W\cup_i CA$. The equality holds
before passing to homotopy classes.

Source: This naturality of representatives is derived here for the obstruction in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.72, p. 417. -/
theorem obstruction_naturality {A' W' : TopCat.{u}} {i' : A' ⟶ W'} (a : A' ⟶ A)
    (w : W' ⟶ W) (sq : a ≫ i = i' ≫ w) (l : A ⟶ homotopyFiber k b)
    (hl : l ≫ homotopyFiberToTotal k b = i ≫ f) :
    mappingConeMap (Arrow.homMk a w sq) ≫ obstruction i f k b l hl =
      obstruction i' (w ≫ f) k b (a ≫ l) (by rw [Category.assoc, hl, ← Category.assoc, sq,
        Category.assoc]) := by
  apply pushout.hom_ext
  · rw [mappingConeMap_inl_assoc]; exact (Category.assoc ..).trans
      ((congrArg (w ≫ ·) (obstruction_base i f k b l hl)).trans
        ((Category.assoc ..).symm.trans (obstruction_base ..).symm))
  · rw [mappingConeMap_inr_assoc]; exact (Category.assoc ..).trans
      ((congrArg (coneMap a ≫ ·) (obstruction_cone i f k b l hl)).trans
        ((lift_natural a k b).trans (obstruction_cone ..).symm))

private theorem cone_to_lift (g : cone W ⟶ K) (hf : coneBase W ≫ g = f ≫ k)
    (hb : conePoint W ≫ g = TopCat.const b) :
    ∃ l : W ⟶ homotopyFiber k b, l ≫ homotopyFiberToTotal k b = f ∧ coneMapOfLift k b l = g := by
  let q := pathsOfCone g
  have e₀ : q ≫ pathEvalZero K = f ≫ k := hf
  have e₁ : q ≫ pathEvalOne K = TopCat.const b := by
    ext w; change g (coneCylinder W (w, 1)) = b
    exact (congrArg g (coneCylinder_eq_conePoint_of_snd_eq_one W (w, 1) rfl)).trans
      (ConcreteCategory.congr_hom hb PUnit.unit)
  let l := assemble k b f q e₀ e₁
  have hq : l ≫ homotopyFiberPath k b = q := pullback.lift_snd ..
  refine ⟨l, assemble_total .., cone_ext (fun w t ↦ ?_) ((apex_coneMapOfLift ..).trans hb.symm)⟩
  rw [coneMapOfLift_eval]; exact DFunLike.congr_fun (ConcreteCategory.congr_hom hq w) t

/-- **Relative lifts are exactly extensions of the obstruction across the cone.** Given
$i:A\to W$, $f:W\to X$, $k:X\to K$, $b\in K$ and a lift $l$ of $fi$ to the homotopy
fiber over $b$, a lift of $f$ restricting exactly to $l$ exists if and only if the map
$W\cup_i CA\to K$ given by $kf$ and the paths of $l$ extends along $W\cup_i CA\to CW$.
No cofibration assumption on $i$ is needed for this strict extension criterion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, proof of Proposition 4.72, p. 417, for the principal stage of a
Postnikov tower. The general attaching-map formulation is derived here. -/
theorem exists_lift_iff_extends (l : A ⟶ homotopyFiber k b)
    (hl : l ≫ homotopyFiberToTotal k b = i ≫ f) :
    (∃ L : W ⟶ homotopyFiber k b, L ≫ homotopyFiberToTotal k b = f ∧ i ≫ L = l) ↔
      ∃ g : cone W ⟶ K, comparison i ≫ g = obstruction i f k b l hl := by
  constructor
  · rintro ⟨L, hL, h⟩; refine ⟨coneMapOfLift k b L, ?_⟩; apply pushout.hom_ext
    · simp only [comparison, pushout.inl_desc_assoc]; exact (base_coneMapOfLift k b L).trans
        ((congrArg (· ≫ k) hL).trans (obstruction_base i f k b l hl).symm)
    · simp only [comparison, pushout.inr_desc_assoc, lift_natural, h]
      exact (obstruction_cone ..).symm
  · rintro ⟨g, hg⟩
    have hw := congrArg (fun z ↦ pushout.inl i (coneBase A) ≫ z) hg
    have ha := congrArg (fun z ↦ pushout.inr i (coneBase A) ≫ z) hg
    simp only [comparison, pushout.inl_desc_assoc, obstruction_base] at hw
    simp only [comparison, pushout.inr_desc_assoc, obstruction_cone] at ha
    have hb : conePoint W ≫ g = TopCat.const b := by
      rw [← conePoint_naturality i, Category.assoc, ha, apex_coneMapOfLift]
    obtain ⟨L, hL, hg'⟩ := cone_to_lift f k b g hw hb
    refine ⟨L, hL, fiber_ext k b (by rw [Category.assoc, hL, hl]) ?_⟩
    rw [← hg', lift_natural] at ha
    ext a t; exact (coneMapOfLift_eval k b (i ≫ L) a t).symm.trans
      ((ConcreteCategory.congr_hom ha _).trans (coneMapOfLift_eval k b l a t))

private theorem cone_null (g : cone W ⟶ K) :
    g.hom.Homotopic (.const _ (g (conePoint W PUnit.unit))) := by
  cases isEmpty_or_nonempty W with
  | inl he =>
    have e : g.hom = .const _ (g (conePoint W PUnit.unit)) :=
      ContinuousMap.ext fun w ↦ congrArg g (cone_eq_conePoint_of_isEmpty W w)
    rw [e]
  | inr h => exact ⟨(ContinuousMap.Homotopy.refl g.hom).comp (coneContractingHomotopy W)⟩


/-- **A relative principal lift exists exactly when its mapping-cone obstruction is null.**
Let $A\subseteq W$ have the homotopy extension property, $f:W\to X$, $k:X\to K$, and
$b\in K$. Fix a lift $l$ of $f|_A$ to the homotopy fiber of $k$ over $b$. It extends
to a lift of $f$ agreeing on all of $A$ if and only if the map $W\cup_A CA\to K$ given
by $kf$ and the paths of $l$ is freely nullhomotopic. The nullhomotopy need not fix the
cone point or have any specified constant as its endpoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, Proposition 4.72, p. 417. This is the geometric criterion before
identification with cohomology. The form for arbitrary target spaces and pairs with the
homotopy extension property is derived here. -/
theorem exists_lift_iff_null (S : Set W) (hS : S.HasHomotopyExtensionProperty.{u, u})
    (l : TopCat.of S ⟶ homotopyFiber k b)
    (hl : l ≫ homotopyFiberToTotal k b = subspaceIncl S ≫ f) :
    (∃ L : W ⟶ homotopyFiber k b, L ≫ homotopyFiberToTotal k b = f ∧ subspaceIncl S ≫ L = l) ↔
      ∃ c : K, (obstruction (subspaceIncl S) f k b l hl).hom.Homotopic (.const _ c) := by
  let j := subspaceIncl (X := W) S
  let C := mappingCone (Arrow.mk j)
  let O := obstruction j f k b l hl
  let inc : W ⟶ C := pushout.inl j (coneBase (TopCat.of S))
  let cyl := mappingConeCylinder (Arrow.mk j)
  let tip := mappingConePoint (Arrow.mk j) PUnit.unit
  constructor
  · intro e; obtain ⟨g, h⟩ := (exists_lift_iff_extends j f k b l hl).mp e
    obtain ⟨H⟩ := cone_null g; refine ⟨g (conePoint W PUnit.unit), ?_⟩; rw [← h]
    exact ⟨H.compContinuousMap (comparison j).hom⟩
  · rintro ⟨c, ⟨D⟩⟩
    let F : C(J × W, K) := D.toContinuousMap.comp ((ContinuousMap.id J).prodMap inc.hom)
    let G : C(J, K) := D.toContinuousMap.comp ((ContinuousMap.id J).prodMk (.const _ tip))
    let H : C((J × J) × S, K) := ⟨fun z ↦ D (z.1.1, cyl (z.2, I.homeomorph.symm z.1.2)),
      D.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (cyl.hom.continuous.comp
        (continuous_snd.prodMk
          (I.homeomorph.symm.continuous.comp (continuous_snd.comp continuous_fst)))))⟩
    have bot (t : J) (a : S) : H ((t, 0), a) = F (t, a.val) := by
      change D (t, cyl (a, I.homeomorph.symm 0)) = D (t, inc a.val)
      exact congrArg (fun z ↦ D (t, z))
        (ConcreteCategory.congr_hom (ι₀_mappingConeCylinder (Arrow.mk j)) a)
    have top (t : J) (a : S) : H ((t, 1), a) = G t := by
      change D (t, cyl (a, I.homeomorph.symm 1)) = D (t, tip)
      exact congrArg (fun z ↦ D (t, z))
        (ConcreteCategory.congr_hom (ι₁_mappingConeCylinder (Arrow.mk j)) a)
    obtain ⟨P, hi, he, ha⟩ := fill hS F G c (fun w ↦ D.apply_one _) (D.apply_one _)
      H bot top (fun t a ↦ D.apply_one _)
    let q : W ⟶ pathObject K := TopCat.ofHom
      ⟨fun w ↦ (P w).comp ⟨I.homeomorph, I.homeomorph.continuous⟩,
      (continuous_precomp _).comp P.continuous⟩
    have h₀ : q ≫ pathEvalZero K = f ≫ k := by
      ext w; change P w (I.homeomorph.{u} 0) = _; rw [I.homeomorph_zero, hi]
      exact (D.apply_zero _).trans (ConcreteCategory.congr_hom (obstruction_base ..) w)
    have h₁ : q ≫ pathEvalOne K = TopCat.const b := by
      ext w; change P w (I.homeomorph.{u} 1) = _; rw [I.homeomorph_one, he]
      have z := (D.apply_zero tip); refine z.trans ?_
      exact ConcreteCategory.congr_hom (show mappingConePoint (Arrow.mk j) ≫ O = TopCat.const b by
        rw [mappingConePoint, Category.assoc]; exact
          (congrArg (conePoint _ ≫ ·) (obstruction_cone j f k b l hl)).trans
            (apex_coneMapOfLift ..)) PUnit.unit
    let L := assemble k b f q h₀ h₁
    refine ⟨L, assemble_total .., fiber_ext k b (by rw [Category.assoc, assemble_total, hl]) ?_⟩
    have hL : L ≫ homotopyFiberPath k b = q := pullback.lift_snd ..
    rw [Category.assoc, hL]; ext a t; change P a.val (I.homeomorph t) = _; rw [ha]
    change D (0, cyl (a, I.homeomorph.symm (I.homeomorph t))) = _
    rw [I.homeomorph.symm_apply_apply, D.apply_zero]
    exact (ConcreteCategory.congr_hom (obstruction_cone j f k b l hl) _).trans
      (coneMapOfLift_eval k b l a t)

end TopCat.RelativeLift
