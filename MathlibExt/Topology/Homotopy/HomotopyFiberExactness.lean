/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Exactness for projection from a homotopy fiber

The compact-open homotopy fiber carries paths from the image point to the chosen basepoint.
A relative nullhomotopy of a composite gives a lift whose projection is the original map,
not merely homotopic to it. Applied to cubes, this gives exactness at the source. Lifting
a homotopy of the projection gives exactness at the homotopy fiber as well.

## References

* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition, Chapter 8, §6, pp. 61–62; Chapter 5, §2, p. 41, gives
  the compactly generated convention. Here the stored paths have the opposite orientation.
-/

public section

noncomputable section

open CategoryTheory Limits ContinuousMap Set HomotopyGroup
open scoped Topology Topology.Homotopy

universe u v

namespace TopCat

variable {X B : TopCat.{u}} (f : X ⟶ B)

-- Assemble a continuous family of points and paths in the existing categorical pullback.
private abbrev Coordinates (b : B) :=
  {p : X × C(I.{u}, B) // p.2 0 = f p.1 ∧ p.2 1 = b}

private def assemble (b : B) : TopCat.of (Coordinates f b) ⟶ homotopyFiber f b := by
  let U := TopCat.of PUnit.{u + 1}
  let D := TopCat.of (Coordinates f b)
  let a : D ⟶ X := ofHom ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  let l : D ⟶ pathObject B := ofHom ⟨fun p ↦ p.val.2, continuous_snd.comp continuous_subtype_val⟩
  let j : D ⟶ X ⨯ U := prod.lift a (TopCat.const PUnit.unit)
  refine pullback.lift j l ?_
  apply prod.hom_ext
  · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
    rw [← Category.assoc, show j ≫ prod.fst = a from prod.lift_fst ..]
    exact ConcreteCategory.hom_ext _ _ fun p ↦ p.2.1.symm
  · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
    exact ConcreteCategory.hom_ext _ _ fun p ↦ p.2.2.symm

private theorem assemble_total (b : B) (p : Coordinates f b) :
    homotopyFiberToTotal f b (assemble f b p) = p.val.1 := by
  have h : assemble f b ≫ homotopyFiberToTotal f b =
      ofHom (⟨fun w ↦ w.val.1, continuous_fst.comp continuous_subtype_val⟩ :
        C(Coordinates f b, X)) := by
    simp [assemble, homotopyFiberToTotal, homotopyPullbackLeft]
  exact ConcreteCategory.congr_hom h p

private theorem assemble_path (b : B) (p : Coordinates f b) :
    homotopyFiberPath f b (assemble f b p) = p.val.2 := by
  have h : assemble f b ≫ homotopyFiberPath f b =
      ofHom (⟨fun w ↦ w.val.2, continuous_snd.comp continuous_subtype_val⟩ :
        C(Coordinates f b, pathObject B)) := by
    simp [assemble, homotopyFiberPath, homotopyPullbackPath]
  exact ConcreteCategory.congr_hom h p

-- The point above x carrying the constant path at f(x).
def homotopyFiberBase (x : X) : homotopyFiber f (f x) :=
  assemble f (f x) ⟨(x, ContinuousMap.const _ (f x)), rfl, rfl⟩

@[simp] theorem homotopyFiberBase_total (x : X) :
    homotopyFiberToTotal f (f x) (homotopyFiberBase f x) = x := assemble_total ..

@[simp] theorem homotopyFiberBase_path (x : X) :
    homotopyFiberPath f (f x) (homotopyFiberBase f x) = ContinuousMap.const _ (f x) :=
  assemble_path ..

/-- **Lifts to the homotopy fiber and relative nullhomotopies.** Let $f:X\to B$ be continuous,
$x\in X$, and let $g:Z\to X$ be constant with value $x$ on a subset $S$. There is a lift of
$g$ to the homotopy fiber over $f(x)$, constant on $S$ at the point with constant path, if and
only if $f\circ g$ is homotopic to the constant at $f(x)$ relative to $S$. The projection of
the lift must equal $g$ everywhere. No fibration assumption is needed.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, pp. 61–62, for the based lifting argument in compactly generated
spaces. Here an arbitrary subset is fixed and the path object has the compact-open topology. -/
theorem exists_homotopyFiberLift_iff {Z : Type v} [TopologicalSpace Z] (x : X) (g : C(Z, X))
    (S : Set Z) (hg : ∀ z ∈ S, g z = x) :
    (∃ k : C(Z, homotopyFiber f (f x)), (homotopyFiberToTotal f (f x)).hom.comp k = g ∧
      ∀ z ∈ S, k z = homotopyFiberBase f x) ↔
    (f.hom.comp g).HomotopicRel (ContinuousMap.const Z (f x)) S := by
  constructor
  · rintro ⟨k, hk, hS⟩
    let P := (homotopyFiberPath f (f x)).hom.comp k
    refine ⟨{ toFun p := P p.2 (I.homeomorph.symm p.1)
              continuous_toFun := continuous_eval.comp ((P.continuous.comp continuous_snd).prodMk
                (I.homeomorph.symm.continuous.comp continuous_fst))
              map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro z
      exact (ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (TopCat.const (f x)))
        (k z)).trans (congrArg f (DFunLike.congr_fun hk z))
    · intro z
      exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (TopCat.const (f x)))
        (k z)
    · intro t z hz; change homotopyFiberPath f (f x) (k z) _ = f (g z)
      rw [hS z hz, homotopyFiberBase_path, hg z hz]; rfl
  · rintro ⟨H⟩
    let P : C(Z, C(I.{u}, B)) := ((H.toContinuousMap.comp
      ⟨fun p : Z × I.{u} ↦ (I.homeomorph p.2, p.1),
        (I.homeomorph.continuous.comp continuous_snd).prodMk continuous_fst⟩)).curry
    let K : C(Z, Coordinates f (f x)) := ⟨fun z ↦ ⟨(g z, P z), H.apply_zero z, H.apply_one z⟩,
      (g.continuous.prodMk P.continuous).subtype_mk _⟩
    refine ⟨(assemble f (f x)).hom.comp K, ContinuousMap.ext (fun z ↦ assemble_total _ _ _), ?_⟩
    intro z hz; apply congrArg (assemble f (f x)); apply Subtype.ext
    apply Prod.ext (hg z hz); apply ContinuousMap.ext; intro t
    exact (H.eq_fst (I.homeomorph t) hz).trans (congrArg f (hg z hz))

/-- **Exactness at the source on positive homotopy groups.** Let $F$ be the homotopy fiber of
$f:X\to B$ over $f(x)$, pointed at $x$ with its constant path. For every $n\ge1$ the image
of $\pi_n(F)\to\pi_n(X,x)$ is the kernel of $f_*:\pi_n(X,x)\to\pi_n(B,f(x))$. No
fibration hypothesis on $f$ or path-connectedness hypothesis on either space is needed.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, pp. 61–62, for the fiber sequence in compactly generated spaces.
Here the ordinary compact-open topology and paths ending at the basepoint are used. -/
theorem homotopyFiber_range_eq_ker (n : ℕ) (x : X) :
    (mapOfEqMonoidHom (N := Fin (n + 1)) (homotopyFiberToTotal f (f x)).hom
      (homotopyFiberBase_total f x)).range = (mapOfEqMonoidHom f.hom (x := x) rfl).ker := by
  let π := (homotopyFiberToTotal f (f x)).hom
  let w := homotopyFiberBase f x
  ext a
  change (∃ z : π_ (n + 1) _ w, mapOfEq π (homotopyFiberBase_total f x) z = a) ↔
    mapOfEq f.hom (x := x) rfl a = 1
  constructor
  · rintro ⟨z, rfl⟩; induction z using Quotient.inductionOn with | _ p => ?_
    let g := π.comp p.val
    have hb (v) (hv : v ∈ Cube.boundary (Fin (n + 1))) : g v = x :=
      (congrArg π (p.2 v hv)).trans (homotopyFiberBase_total f x)
    have h := (exists_homotopyFiberLift_iff f x g _ hb).mp ⟨p.val, rfl, p.2⟩
    exact Quotient.sound h
  · induction a using Quotient.inductionOn with | _ p => ?_
    intro h
    have H : (f.hom.comp p.val).HomotopicRel (ContinuousMap.const _ (f x)) (Cube.boundary _) :=
      Quotient.exact h
    obtain ⟨k, hk, hb⟩ := (exists_homotopyFiberLift_iff f x p.val _ p.2).mpr H
    refine ⟨Quotient.mk _ (⟨k, hb⟩ : GenLoop (Fin (n + 1)) _ w), ?_⟩
    exact congrArg Quotient.mk' (GenLoop.ext _ _ (fun v ↦ DFunLike.congr_fun hk v))

private theorem fiber_ext {b : B} {a c : homotopyFiber f b}
    (h : homotopyFiberToTotal f b a = homotopyFiberToTotal f b c)
    (hp : homotopyFiberPath f b a = homotopyFiberPath f b c) : a = c := by
  let U := TopCat.of PUnit.{u + 1}
  have e : (TopCat.const a : U ⟶ _) = TopCat.const c := by
    apply homotopyPullback_hom_ext
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ h
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ Subsingleton.elim _ _
    · exact ConcreteCategory.hom_ext _ _ fun _ ↦ hp
  exact ConcreteCategory.congr_hom e PUnit.unit

/-- **Including based loops in a homotopy fiber.** For a continuous map $f:X\to B$ and $x\in X$,
a loop based at $f(x)$ determines the point of the homotopy fiber over $f(x)$ whose source
coordinate is $x$ and whose path coordinate is that loop. The inclusion is continuous for
the compact-open topology.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, p. 61, for the inclusion in compactly generated spaces. -/
def loopToHomotopyFiber (x : X) : C(_root_.Path (f x) (f x), homotopyFiber f (f x)) := by
  let k : C(_root_.Path (f x) (f x), Coordinates f (f x)) :=
    ⟨fun p ↦ ⟨(x, p.toContinuousMap.comp (ContinuousMap.ofClass I.homeomorph)), p.source, p.target⟩,
      (continuous_const.prodMk (((ContinuousMap.ofClass I.homeomorph).continuous_precomp).comp
        (continuous_induced_dom (f := fun p : _root_.Path (f x) (f x) ↦ p.toContinuousMap))))
        |>.subtype_mk _⟩
  exact (assemble f (f x)).hom.comp k

@[simp] theorem loopToHomotopyFiber_total (x : X) (p : _root_.Path (f x) (f x)) :
    homotopyFiberToTotal f (f x) (loopToHomotopyFiber f x p) = x := assemble_total ..

@[simp] theorem loopToHomotopyFiber_path (x : X) (p : _root_.Path (f x) (f x)) :
    homotopyFiberPath f (f x) (loopToHomotopyFiber f x p) =
      p.toContinuousMap.comp (ContinuousMap.ofClass I.homeomorph) := assemble_path ..

@[simp] theorem loopToHomotopyFiber_refl (x : X) :
    loopToHomotopyFiber f x (_root_.Path.refl (f x)) = homotopyFiberBase f x := by
  apply fiber_ext f
  · exact (loopToHomotopyFiber_total ..).trans (homotopyFiberBase_total ..).symm
  · rw [loopToHomotopyFiber_path, homotopyFiberBase_path]; rfl

section Transport

variable {Z : Type v} [TopologicalSpace Z] {b : B} (k : C(Z, homotopyFiber f b))
    {g : C(Z, X)} (H : ((homotopyFiberToTotal f b).hom.comp k).Homotopy g)

-- At time t the new stored path traverses the projected track backwards to the old start,
-- then the old stored path. At time zero this parametrization is exactly the old path.
private def carriedPath : C((unitInterval × Z) × unitInterval, B) := by
  let phase (p : (unitInterval × Z) × unitInterval) : ℝ := (p.2 : ℝ) * (1 + (p.1.1 : ℝ)) - p.1.1
  have hc : Continuous phase := by dsimp [phase]; fun_prop
  let clamp := projIcc (0 : ℝ) 1 zero_le_one
  let F (p : (unitInterval × Z) × unitInterval) := f (H (clamp (-phase p), p.1.2))
  let G (p : (unitInterval × Z) × unitInterval) :=
    homotopyFiberPath f b (k p.1.2) (I.homeomorph.symm (clamp (phase p)))
  refine ⟨fun p ↦ if phase p ≤ 0 then F p else G p, continuous_if_le hc continuous_const
    (f.hom.continuous.comp (H.continuous.comp ((continuous_projIcc.comp hc.neg).prodMk
      continuous_fst.snd))).continuousOn (continuous_eval.comp
        (((homotopyFiberPath f b).hom.continuous.comp (k.continuous.comp continuous_fst.snd)).prodMk
          (I.homeomorph.symm.continuous.comp (continuous_projIcc.comp hc)))).continuousOn ?_⟩
  intro p hp; dsimp [F, G, clamp]; rw [hp]; simp only [neg_zero, projIcc_left]
  exact (congrArg f (H.apply_zero p.1.2)).trans
    (ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (TopCat.const b)) (k p.1.2)).symm

private theorem carried_start (t : unitInterval) (z : Z) :
    carriedPath f k H ((t, z), 0) = f (H (t, z)) := by
  simp [carriedPath, projIcc, t.2.1, t.2.2]

private theorem carried_end (t : unitInterval) (z : Z) :
    carriedPath f k H ((t, z), 1) = b := by
  have he : (1 : ℝ) * (1 + (t : ℝ)) - t = 1 := by ring
  simp only [carriedPath, ContinuousMap.coe_mk, show ((1 : unitInterval) : ℝ) = 1 from rfl, he,
    not_le.mpr zero_lt_one, ↓reduceIte, projIcc_right]
  exact ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (TopCat.const b)) (k z)

private theorem carried_zero (z : Z) (s : unitInterval) :
    carriedPath f k H ((0, z), s) = homotopyFiberPath f b (k z) (I.homeomorph.symm s) := by
  simp only [carriedPath, ContinuousMap.coe_mk, show ((0 : unitInterval) : ℝ) = 0 from rfl,
    add_zero, mul_one, sub_zero]
  split_ifs with hs
  · obtain rfl : s = 0 := Subtype.ext (le_antisymm hs s.2.1)
    simp only [show ((0 : unitInterval) : ℝ) = 0 from rfl, neg_zero, projIcc_left]
    refine (congrArg f (H.apply_zero z)).trans ?_
    exact (ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (TopCat.const b)) (k z)).symm
  · rw [projIcc_val]

private theorem carried_fixed (x : X) (z : Z) (hx : b = f x)
    (htotal : ∀ t, H (t, z) = x) (hpath : homotopyFiberPath f b (k z) = ContinuousMap.const _ b)
    (t s : unitInterval) : carriedPath f k H ((t, z), s) = b := by
  simp only [carriedPath, ContinuousMap.coe_mk]; split_ifs
  · rw [htotal, hx]
  · rw [hpath]; rfl

private def carry : C(unitInterval × Z, homotopyFiber f b) := by
  let P : C(unitInterval × Z, pathObject B) := ((carriedPath f k H).comp
    ((ContinuousMap.id _).prodMap (ContinuousMap.ofClass I.homeomorph))).curry
  let K : C(unitInterval × Z, Coordinates f b) := ⟨fun w ↦ ⟨(H w, P w),
    carried_start _ _ _ w.1 w.2, carried_end _ _ _ w.1 w.2⟩,
    (H.continuous.prodMk P.continuous).subtype_mk _⟩
  exact (assemble f b).hom.comp K

private theorem carry_total (t : unitInterval) (z : Z) :
    homotopyFiberToTotal f b (carry f k H (t, z)) = H (t, z) := assemble_total ..

private theorem carry_path (t : unitInterval) (z : Z) (s : I.{u}) :
    homotopyFiberPath f b (carry f k H (t, z)) s = carriedPath f k H ((t, z), I.homeomorph s) :=
  DFunLike.congr_fun (assemble_path _ _ _) s

private theorem carry_zero (z : Z) : carry f k H (0, z) = k z := by
  apply fiber_ext f
  · exact (carry_total f k H 0 z).trans (H.apply_zero z)
  · ext s; rw [carry_path, carried_zero, I.homeomorph.symm_apply_apply]

end Transport

/-- **Lifting a homotopy through the homotopy-fiber projection.** For a continuous map
$f:X\to B$ and $b\in B$, the projection $F_b\to X$ from the compact-open homotopy fiber
has the homotopy lifting property for all parameter spaces. The lift starts at the supplied
map to $F_b$ and projects to the given homotopy at every time.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, p. 61, for the fiber projection as a pullback of a path
fibration in compactly generated spaces. The stored paths here run from $f(x)$ to $b$. -/
theorem homotopyFiberToTotal_lifts_homotopy {Z : Type v} [TopologicalSpace Z] (b : B)
    (k : C(Z, homotopyFiber f b)) {g : C(Z, X)}
    (H : ((homotopyFiberToTotal f b).hom.comp k).Homotopy g) :
    ∃ K : C(unitInterval × Z, homotopyFiber f b), (∀ z, K (0, z) = k z) ∧
      ∀ t z, homotopyFiberToTotal f b (K (t, z)) = H (t, z) :=
  ⟨carry f k H, carry_zero f k H, carry_total f k H⟩

-- With a nullhomotopy of the projection, the lifted homotopy ends in the loop space above x.
private theorem deform_to_loops {Z : Type v} [TopologicalSpace Z] (x : X)
    (k : C(Z, homotopyFiber f (f x))) (S : Set Z) (hb : ∀ z ∈ S, k z = homotopyFiberBase f x)
    (H₀ : ((homotopyFiberToTotal f (f x)).hom.comp k).HomotopicRel (ContinuousMap.const _ x) S) :
    ∃ l : C(Z, _root_.Path (f x) (f x)), (∀ z ∈ S, l z = _root_.Path.refl (f x)) ∧
      k.HomotopicRel ((loopToHomotopyFiber f x).comp l) S := by
  obtain ⟨H⟩ := H₀
  let T := H.toHomotopy
  let l : C(Z, _root_.Path (f x) (f x)) :=
    ⟨fun z ↦ { toFun s := carriedPath f k T ((1, z), s)
               continuous_toFun := (carriedPath f k T).continuous.comp
                 (continuous_const.prodMk continuous_id)
               source' := (carried_start f k T 1 z).trans (congrArg f (T.apply_one z))
               target' := carried_end f k T 1 z },
      _root_.Path.continuous_uncurry_iff.mp ((carriedPath f k T).continuous.comp
        ((continuous_const.prodMk continuous_fst).prodMk continuous_snd))⟩
  have htotal (z) (hz : z ∈ S) (t) : T (t, z) = x :=
    (H.eq_fst t hz).trans ((congrArg (homotopyFiberToTotal f (f x)) (hb z hz)).trans
      (homotopyFiberBase_total f x))
  have hfixed (z) (hz : z ∈ S) (t s) : carriedPath f k T ((t, z), s) = f x :=
    carried_fixed f k T x z rfl (htotal z hz)
      ((congrArg (homotopyFiberPath f (f x)) (hb z hz)).trans (homotopyFiberBase_path f x)) t s
  refine ⟨l, fun z hz ↦ _root_.Path.ext (funext (hfixed z hz 1)), ⟨?_⟩⟩
  refine { toContinuousMap := carry f k T
           map_zero_left := carry_zero f k T
           map_one_left := ?_
           prop' := ?_ }
  · intro z; apply fiber_ext f
    · exact ((carry_total f k T 1 z).trans (T.apply_one z)).trans
        (loopToHomotopyFiber_total f x (l z)).symm
    · ext t; exact (carry_path f k T 1 z t).trans
        (DFunLike.congr_fun (loopToHomotopyFiber_path f x (l z)) t).symm
  · intro t z hz; change carry f k T (t, z) = k z
    rw [hb z hz]; apply fiber_ext f
    · exact ((carry_total f k T t z).trans (htotal z hz t)).trans (homotopyFiberBase_total f x).symm
    · ext s; rw [carry_path, homotopyFiberBase_path]; exact hfixed z hz t _

/-- **Exactness at the homotopy fiber in positive degrees.** Let $F$ be the homotopy fiber of
$f:X\to B$ over $f(x)$, with the constant path as basepoint above $x$. For $n\ge1$, the image
of $\pi_n(\Omega B)\to\pi_n(F)$ induced by including the loops above $x$ is the kernel of the
projection $\pi_n(F)\to\pi_n(X,x)$. Loops in $B$ are based at $f(x)$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, pp. 61–62, for the fiber sequence in compactly generated spaces.
Here paths have the ordinary compact-open topology and run in the opposite direction. -/
theorem loopToHomotopyFiber_range_eq_ker (n : ℕ) (x : X) :
    (mapOfEqMonoidHom (N := Fin (n + 1)) (loopToHomotopyFiber f x)
      (loopToHomotopyFiber_refl f x)).range =
      (mapOfEqMonoidHom (homotopyFiberToTotal f (f x)).hom (homotopyFiberBase_total f x)).ker := by
  let π := (homotopyFiberToTotal f (f x)).hom
  let j := loopToHomotopyFiber f x
  ext a
  change (∃ z : π_ (n + 1) _ (_root_.Path.refl (f x)),
    mapOfEq j (loopToHomotopyFiber_refl f x) z = a) ↔ mapOfEq π (homotopyFiberBase_total f x) a = 1
  constructor
  · rintro ⟨z, rfl⟩; induction z using Quotient.inductionOn with | _ p => ?_
    exact congrArg Quotient.mk' (GenLoop.ext _ (GenLoop.const (x := x))
      (fun v ↦ loopToHomotopyFiber_total f x (p v)))
  · induction a using Quotient.inductionOn with | _ p => ?_
    intro h
    have H : (π.comp p.val).HomotopicRel (ContinuousMap.const _ x) (Cube.boundary _) :=
      Quotient.exact h
    obtain ⟨l, hb, hl⟩ := deform_to_loops f x p.val _ p.2 H
    exact ⟨Quotient.mk _ (⟨l, hb⟩ : GenLoop (Fin (n + 1)) _ (_root_.Path.refl (f x))),
      Quotient.sound hl.symm⟩

/-- **Exactness at the path components of the homotopy fiber.** For $f:X\to B$, point $x\in X$,
and homotopy fiber $F$ over $f(x)$, the components of $F$ reached by based loops in $B$ are
exactly those that project into the path component of $x$. Here components form sets, not
necessarily groups, and neither $X$ nor $B$ is assumed path-connected.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 8, §6, pp. 61–62, for pointed-set exactness in compactly generated
spaces. Here the ordinary compact-open path object is used with the paths reversed. -/
theorem loopToHomotopyFiber_range_components (x : X) :
    Set.range (zerothHomotopyMap (ofHom (loopToHomotopyFiber f x))) =
      zerothHomotopyMap (homotopyFiberToTotal f (f x)) ⁻¹' {ZerothHomotopy.mk x} := by
  ext c
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective c
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨l, rfl⟩ := ZerothHomotopy.mk_surjective d
    rw [← hd]
    exact congrArg ZerothHomotopy.mk (loopToHomotopyFiber_total f x l)
  · intro hc
    obtain ⟨p⟩ := (Quotient.exact hc : Joined (homotopyFiberToTotal f (f x) a) x)
    let k := ContinuousMap.const Unit a
    have H : ((homotopyFiberToTotal f (f x)).hom.comp k).HomotopicRel
        (ContinuousMap.const _ x) ∅ := homotopicRel_empty.mpr ⟨p.toHomotopyConst⟩
    obtain ⟨l, _, ⟨L⟩⟩ := deform_to_loops f x k ∅ (fun _ h ↦ h.elim) H
    refine ⟨ZerothHomotopy.mk (l ()), ?_⟩
    exact (ZerothHomotopy.sound (L.toHomotopy.evalAt ())).symm

end TopCat
