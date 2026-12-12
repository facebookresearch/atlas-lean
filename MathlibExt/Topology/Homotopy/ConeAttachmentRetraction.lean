/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Category.TopCat.MappingCone
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CompactOpen
import Mathlib.Tactic

/-! # Strict extensions and retractions of a cone attachment

For a map $i:A\to X$ the old space is the target summand of the mapping cone.
The other summand supplies a cylinder whose terminal face is one point. Keep
that point as part of the data even when the attaching space is empty.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Set Function
open scoped unitInterval
universe u
namespace ConeAttachment

variable {A X Y : TopCat.{u}}
abbrev Space (i : A ⟶ X) := TopCat.mappingCone (Arrow.mk i)
abbrev old (i : A ⟶ X) : X ⟶ Space i := TopCat.mappingConeInclusion.app (Arrow.mk i)
abbrev apex (i : A ⟶ X) : Space i := TopCat.mappingConePoint (Arrow.mk i) PUnit.unit
abbrev ray (i : A ⟶ X) := TopCat.mappingConeNullHomotopy (Arrow.mk i)

private theorem ray_zero (i : A ⟶ X) (a : A) : ray i (0, a) = old i (i a) :=
  (ray i).apply_zero a
private theorem ray_one (i : A ⟶ X) (a : A) : ray i (1, a) = apex i := (ray i).apply_one a

abbrev Extensions (i : A ⟶ X) (g : X ⟶ Y) := {e : Space i ⟶ Y // old i ≫ e = g}

structure Filling (i : A ⟶ X) (g : X ⟶ Y) where
  tip : Y
  homotopy : TopCat.Homotopy (i ≫ g) (TopCat.const tip)

private lemma filling_ext {i : A ⟶ X} {g : X ⟶ Y} {a b : Filling i g}
    (ht : a.tip = b.tip) (hh : ∀ t x, a.homotopy (t, x) = b.homotopy (t, x)) : a = b := by
  obtain ⟨a, f⟩ := a; obtain ⟨b, h⟩ := b; dsimp at ht; subst b; congr 1; ext ⟨t, x⟩; exact hh t x

variable {i : A ⟶ X} {g : X ⟶ Y}

def read (e : Extensions i g) : Filling i g where
  tip := e.val (apex i)
  homotopy :=
    { toFun := fun p ↦ e.val (ray i p)
      continuous_toFun := e.val.hom.continuous.comp (ray i).continuous
      map_zero_left := fun a ↦ (congrArg e.val (ray_zero i a)).trans
        (ConcreteCategory.congr_hom e.property (i a))
      map_one_left := fun a ↦ congrArg e.val (ray_one i a) }

private def conePart (d : Filling i g) : TopCat.cone A ⟶ Y :=
  pushout.desc d.homotopy.h (TopCat.const d.tip) (by rw [TopCat.Homotopy.ι₁_h]; rfl)

private lemma base_part (d : Filling i g) : TopCat.coneBase A ≫ conePart d = i ≫ g := by
  rw [← TopCat.ι₀_coneCylinder, Category.assoc]
  change TopCat.ι₀ ≫ pushout.inl _ _ ≫ pushout.desc _ _ _ = _
  rw [pushout.inl_desc, TopCat.Homotopy.ι₀_h]

def realize (d : Filling i g) : Extensions i g :=
  ⟨pushout.desc g (conePart d) (base_part d).symm, pushout.inl_desc ..⟩

@[simp] theorem realize_old (d : Filling i g) (x : X) : (realize d).val (old i x) = g x :=
  ConcreteCategory.congr_hom (realize d).property x

@[simp] theorem realize_apex (d : Filling i g) : (realize d).val (apex i) = d.tip := by
  change (TopCat.conePoint A ≫ pushout.inr i _ ≫ pushout.desc _ _ _) PUnit.unit = _
  rw [pushout.inr_desc, TopCat.conePoint, conePart, pushout.inr_desc]; rfl

@[simp] theorem realize_ray (d : Filling i g) (t : unitInterval) (a : A) :
    (realize d).val (ray i (t, a)) = d.homotopy (t, a) := by
  let p : ↑(A ⊗ TopCat.I) := (a, TopCat.I.homeomorph.symm t)
  change (TopCat.coneCylinder A ≫ pushout.inr i _ ≫ pushout.desc _ _ _) p = _
  rw [pushout.inr_desc, TopCat.coneCylinder, conePart, pushout.inl_desc,
    TopCat.Homotopy.h_hom_apply]
  simp [p]

/- Equality of maps tested on the old space, apex and radial tracks, including empty A. -/
private theorem ext {e f : Space i ⟶ Y}
    (ho : ∀ x, e (old i x) = f (old i x)) (ha : e (apex i) = f (apex i))
    (hr : ∀ t x, e (ray i (t, x)) = f (ray i (t, x))) : e = f := by
  apply pushout.hom_ext
  · exact TopCat.ext ho
  · apply pushout.hom_ext
    · apply TopCat.ext; rintro ⟨a, t⟩
      have h := hr (TopCat.I.homeomorph t) a
      change e (TopCat.mappingConeCylinder (Arrow.mk i) (a, TopCat.I.homeomorph.symm _)) =
        f (TopCat.mappingConeCylinder (Arrow.mk i) (a, TopCat.I.homeomorph.symm _)) at h
      change e (TopCat.mappingConeCylinder (Arrow.mk i) (a, t)) =
        f (TopCat.mappingConeCylinder (Arrow.mk i) (a, t))
      simpa only [Homeomorph.symm_apply_apply] using h
    · apply TopCat.ext; rintro ⟨⟩; exact ha

/-- **Extending a map over a cone attachment amounts to choosing a nullhomotopy.**
Fix an attaching map $i:A\to X$ and $g:X\to Y$. Continuous maps on the mapping cone
restricting exactly to $g$ are in bijection with pairs consisting of a point $y\in Y$
and a homotopy from $gi$ to the constant map at $y$. Both directions recover the
actual maps and homotopies, not merely their homotopy classes.

Source: Derived here from the retraction criterion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
def coordinates (i : A ⟶ X) (g : X ⟶ Y) : Extensions i g ≃ Filling i g where
  toFun := read
  invFun := realize
  left_inv e := by
    apply Subtype.ext; apply ext
    · intro x; exact (realize_old _ x).trans (ConcreteCategory.congr_hom e.property x).symm
    · exact realize_apex _
    · exact realize_ray _
  right_inv d := filling_ext (realize_apex d) (realize_ray d)

/-- **Prescribing the apex value of an extension.** A map $g:X\to Y$ extends across
the cone on $i:A\to X$ with prescribed apex value $y$ exactly when $gi$ is homotopic
to the constant map at that very point. No assumption on $i$ or $A$ is needed.

Source: Derived here from the retraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
theorem prescribed_apex (i : A ⟶ X) (g : X ⟶ Y) (y : Y) :
    (∃ e : Extensions i g, e.val (apex i) = y) ↔
      Nonempty (TopCat.Homotopy (i ≫ g) (TopCat.const y)) := by
  constructor
  · rintro ⟨e, rfl⟩; exact ⟨(read e).homotopy⟩
  · rintro ⟨h⟩; exact ⟨realize ⟨y, h⟩, realize_apex _⟩

theorem extend_iff_nullhomotopic (i : A ⟶ X) (g : X ⟶ Y) :
    Nonempty (Extensions i g) ↔ (i ≫ g).hom.Nullhomotopic := by
  constructor
  · rintro ⟨e⟩; exact ⟨(read e).tip, ⟨(read e).homotopy⟩⟩
  · rintro ⟨y, h⟩; exact ⟨realize ⟨y, h.some⟩⟩

/-- **A cone attachment retracts onto the old space exactly when the inclusion is null.**
Let $A$ be a subspace of $X$. The inclusion of $X$ in $X\cup_A CA$ has a continuous
left inverse exactly when there is a point of $X$ to which the inclusion $A\hookrightarrow X$
is homotopic. This asks for a contraction in $X$, not in $A$.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
theorem retract_iff (S : Set X) :
    let j := TopCat.ofHom (ContinuousMap.subtypeVal S)
    (∃ r : Space j ⟶ X, old j ≫ r = 𝟙 X) ↔ (ContinuousMap.subtypeVal S).Nullhomotopic := by
  intro j; exact nonempty_subtype.symm.trans (extend_iff_nullhomotopic j (𝟙 X))

/- The first parameter varies the extension; the second runs along its cone. -/
structure Square (e f : Extensions i g) where
  tip : Path (e.val (apex i)) (f.val (apex i))
  surface : C(unitInterval × (unitInterval × A), Y)
  start (t a) : surface (0, t, a) = e.val (ray i (t, a))
  finish (t a) : surface (1, t, a) = f.val (ray i (t, a))
  base (s a) : surface (s, 0, a) = g (i a)
  top (s a) : surface (s, 1, a) = tip s

abbrev Relative (e f : Extensions i g) :=
  e.val.hom.HomotopyRel f.val.hom (Set.range (old i))

variable {e f : Extensions i g}

def readSquare (H : Relative e f) : Square e f where
  tip := ⟨⟨fun s ↦ H (s, apex i), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    H.apply_zero _, H.apply_one _⟩
  surface := ⟨fun p ↦ H (p.1, ray i p.2), H.continuous.comp
    (continuous_fst.prodMk ((ray i).continuous.comp continuous_snd))⟩
  start _ _ := H.apply_zero _
  finish _ _ := H.apply_one _
  base s a := (congrArg (fun z ↦ H (s, z)) (ray_zero i a)).trans
    ((H.eq_fst s (Set.mem_range_self (i a))).trans (ConcreteCategory.congr_hom e.property (i a)))
  top s a := congrArg (fun z ↦ H (s, z)) (ray_one i a)

private abbrev Paths (Y : TopCat.{u}) := TopCat.of C(unitInterval, Y)
private def stationary (g : X ⟶ Y) : X ⟶ Paths Y := TopCat.ofHom
  ⟨fun x ↦ ContinuousMap.const _ (g x), ContinuousMap.continuous_of_continuous_uncurry _
    (g.hom.continuous.comp continuous_fst)⟩

private def family (d : Square e f) : Filling i (stationary g) where
  tip := d.tip.toContinuousMap
  homotopy :=
    { toFun := fun p ↦ ⟨fun s ↦ d.surface (s, p),
        d.surface.continuous.comp (continuous_id.prodMk continuous_const)⟩
      continuous_toFun := ContinuousMap.continuous_of_continuous_uncurry _
        (d.surface.continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun a ↦ ContinuousMap.ext (fun s ↦ d.base s a)
      map_one_left := fun a ↦ ContinuousMap.ext (fun s ↦ d.top s a) }

private def slice (d : Square e f) (s : unitInterval) : Space i ⟶ Y :=
  TopCat.ofHom ⟨fun z ↦ (realize (family d)).val z s,
    (continuous_eval_const s).comp (realize (family d)).val.hom.continuous⟩

private lemma slice_old (d : Square e f) (s : unitInterval) (x : X) :
    slice d s (old i x) = g x :=
  congrArg (fun p : C(unitInterval, Y) ↦ p s) (realize_old (family d) x)
private lemma slice_tip (d : Square e f) (s : unitInterval) : slice d s (apex i) = d.tip s :=
  congrArg (fun p : C(unitInterval, Y) ↦ p s) (realize_apex (family d))
private lemma slice_ray (d : Square e f) (s t : unitInterval) (a : A) :
    slice d s (ray i (t, a)) = d.surface (s, t, a) :=
  congrArg (fun p : C(unitInterval, Y) ↦ p s) (realize_ray (family d) t a)

private lemma slice_zero (d : Square e f) : slice d 0 = e.val :=
  ext (fun x ↦ (slice_old d 0 x).trans (ConcreteCategory.congr_hom e.property x).symm)
    ((slice_tip d 0).trans d.tip.source) (fun t a ↦ (slice_ray d 0 t a).trans (d.start t a))
private lemma slice_one (d : Square e f) : slice d 1 = f.val :=
  ext (fun x ↦ (slice_old d 1 x).trans (ConcreteCategory.congr_hom f.property x).symm)
    ((slice_tip d 1).trans d.tip.target) (fun t a ↦ (slice_ray d 1 t a).trans (d.finish t a))

def glueSquare (d : Square e f) : Relative e f where
  toFun p := slice d p.1 p.2
  continuous_toFun := continuous_eval.comp
    (((realize (family d)).val.hom.continuous.comp continuous_snd).prodMk continuous_fst)
  map_zero_left z := ConcreteCategory.congr_hom (slice_zero d) z
  map_one_left z := ConcreteCategory.congr_hom (slice_one d) z
  prop' s _ hz := by
    obtain ⟨x, rfl⟩ := hz
    exact (slice_old d s x).trans (ConcreteCategory.congr_hom e.property x).symm

@[simp] theorem glueSquare_apex (d : Square e f) (s : unitInterval) :
    glueSquare d (s, apex i) = d.tip s := slice_tip d s
@[simp] theorem glueSquare_ray (d : Square e f) (s t : unitInterval) (a : A) :
    glueSquare d (s, ray i (t, a)) = d.surface (s, t, a) := slice_ray d s t a

private lemma square_ext {d d' : Square e f} (ht : ∀ s, d.tip s = d'.tip s)
    (hs : ∀ s t a, d.surface (s, t, a) = d'.surface (s, t, a)) : d = d' := by
  have et : d.tip = d'.tip := Path.ext (funext ht)
  have es : d.surface = d'.surface := ContinuousMap.ext (fun p ↦ hs p.1 p.2.1 p.2.2)
  cases d; cases d'; congr

private def atTime (H : Relative e f) (s : unitInterval) : Space i ⟶ Y :=
  TopCat.ofHom ⟨fun z ↦ H (s, z), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- **Homotopies of cone extensions fixing the old space are squares with an apex path.**
For two extensions over $X\cup_i CA$ of the same map $g:X\to Y$, a homotopy keeping
the values on $X$ fixed throughout corresponds bijectively to a continuous two-parameter
family on $A$ and one path in $Y$. The initial and final sides are the given cone
tracks, the base side stays at $gi$, and the tip side is the single apex path for all
$a\in A$. The apex path is retained even for empty $A$; it need not be constant.

Source: Derived here for the retraction problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
def squareCoordinates (e f : Extensions i g) : Relative e f ≃ Square e f where
  toFun := readSquare
  invFun := glueSquare
  right_inv d := square_ext (glueSquare_apex d) (glueSquare_ray d)
  left_inv H := by
    have eq (s) : slice (readSquare H) s = atTime H s := by
      apply ext
      · intro x; exact (slice_old _ _ _).trans ((H.eq_fst s (Set.mem_range_self x)).trans
          (ConcreteCategory.congr_hom e.property x)).symm
      · exact slice_tip _ _
      · exact slice_ray _ s
    ext ⟨s, z⟩; exact ConcreteCategory.congr_hom (eq s) z

/-- **Prescribing the track of the cone point during a relative homotopy.** For two
extensions agreeing with $g$ on the old space, fix a path between their apex values.
A homotopy keeping $g$ stationary with exactly this apex track exists if and only if
their two cone nullhomotopies bound a continuous square whose top side is that path
and whose bottom side is stationary at $gi$.

Source: Derived here from the cone-attachment problem posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
theorem prescribed_track (e f : Extensions i g) (p : Path (e.val (apex i)) (f.val (apex i))) :
    (∃ H : Relative e f, ∀ s, H (s, apex i) = p s) ↔ ∃ d : Square e f, d.tip = p := by
  constructor
  · rintro ⟨H, h⟩; exact ⟨readSquare H, Path.ext (funext h)⟩
  · rintro ⟨d, hd⟩
    exact ⟨glueSquare d, fun s ↦ (glueSquare_apex d s).trans (DFunLike.congr_fun hd s)⟩

/-- **Cone extensions with both the base map and the apex fixed during homotopy.**
Two extensions agreeing on the old space are homotopic while fixing both the old
space and the cone point precisely when their cone tracks bound a square with
stationary base side and constant apex path. In particular their apex values then agree.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
theorem fixed_apex_iff (e f : Extensions i g) :
    e.val.hom.HomotopicRel f.val.hom (range (old i) ∪ {apex i}) ↔
      ∃ d : Square e f, ∀ t, d.tip t = e.val (apex i) := by
  constructor
  · rintro ⟨K⟩
    let H : Relative e f := { K.toHomotopy with prop' := fun t z hz ↦ K.eq_fst t (Or.inl hz) }
    exact ⟨readSquare H, fun t ↦ K.eq_fst t (Or.inr rfl)⟩
  · rintro ⟨d, h⟩
    refine ⟨{ (glueSquare d).toHomotopy with prop' := ?_ }⟩
    intro t z hz; rcases hz with hz | hz
    · exact (glueSquare d).eq_fst t hz
    · obtain rfl : z = apex i := hz
      exact (glueSquare_apex d t).trans (h t)

/-- **When the attaching space is empty, only the apex value remains to be chosen.**
The cone on the empty space in this pushout convention is one point. Extending a
fixed map from $X$ over this cone attachment is equivalent to choosing an arbitrary
point of the target, even if $X$ is empty.

Source: Derived here to specify the empty case of the criterion posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
def emptyCoordinates [IsEmpty A] (i : A ⟶ X) (g : X ⟶ Y) : Extensions i g ≃ Y :=
  (coordinates i g).trans
    { toFun := Filling.tip
      invFun := fun y ↦ ⟨y, { toFun := fun p ↦ isEmptyElim p.2
                              continuous_toFun := continuous_of_discreteTopology
                              map_zero_left := fun a ↦ isEmptyElim a
                              map_one_left := fun a ↦ isEmptyElim a }⟩
      left_inv := fun _ ↦ filling_ext rfl fun _ a ↦ isEmptyElim a
      right_inv := fun _ ↦ rfl }

@[simp] theorem emptyCoordinates_apply [IsEmpty A] (i : A ⟶ X) (g : X ⟶ Y) (e : Extensions i g) :
    emptyCoordinates i g e = e.val (apex i) := by rfl

section Whisker

variable (g : X ⟶ Y) (x : X) {y : Y}
abbrev pointMap (x : X) : TopCat.of PUnit.{u + 1} ⟶ X := TopCat.const x

private def pathFilling (p : Path (g x) y) : Filling (pointMap x) g where
  tip := y
  homotopy :=
    { toFun := fun z ↦ p z.1
      continuous_toFun := p.continuous.comp continuous_fst
      map_zero_left := fun _ ↦ p.source
      map_one_left := fun _ ↦ p.target }

def along (p : Path (g x) y) : Extensions (pointMap x) g := realize (pathFilling g x p)

@[simp] theorem along_apex (p : Path (g x) y) : (along g x p).val (apex (pointMap x)) = y :=
  realize_apex _
@[simp] theorem along_ray (p : Path (g x) y) (t : unitInterval) (a : PUnit.{u + 1}) :
    (along g x p).val (ray (pointMap x) (t, a)) = p t := realize_ray _ _ _

/- The evaluation laws identify an arbitrary extension along a whisker, with a specified
   apex, with its actual path; no local compactness assumption on X or Y is involved. -/
def trace (e : Extensions (pointMap x) g) (hy : e.val (apex (pointMap x)) = y) : Path (g x) y :=
  { toFun t := e.val (ray (pointMap x) (t, PUnit.unit))
    continuous_toFun := e.val.hom.continuous.comp ((ray (pointMap x)).continuous.comp
      (continuous_id.prodMk continuous_const))
    source' := by rw [ray_zero]; exact ConcreteCategory.congr_hom e.property x
    target' := by rw [ray_one]; exact hy }

@[simp] theorem trace_apply (e : Extensions (pointMap x) g) (hy : e.val (apex (pointMap x)) = y)
    (t : unitInterval) : trace g x e hy t = e.val (ray (pointMap x) (t, PUnit.unit)) := by rfl

theorem along_trace (e : Extensions (pointMap x) g) (hy : e.val (apex (pointMap x)) = y) :
    along g x (trace g x e hy) = e := by
  apply Subtype.ext; apply ext
  · intro a; exact (realize_old _ a).trans (ConcreteCategory.congr_hom e.property a).symm
  · exact (along_apex ..).trans hy.symm
  · rintro t ⟨⟩; exact along_ray ..

/-- **Extensions along a whisker ending at a prescribed point are paths.** Attach
one interval to $X$ at $x$. For fixed $g:X\to Y$ and $y\in Y$, extensions of $g$
sending the other end to $y$ are in bijection with actual paths from $g(x)$ to $y$.
The maps on either side of this bijection have not been divided by homotopy.

Source: Derived here from the cone attachment in the question posed as an exercise in
A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 26(a), p. 157. -/
def pinnedPaths (y : Y) : {e : Extensions (pointMap x) g // e.val (apex (pointMap x)) = y} ≃
    Path (g x) y where
  toFun e := trace g x e.val e.property
  invFun p := ⟨along g x p, along_apex ..⟩
  left_inv e := Subtype.ext (along_trace g x e.val e.property)
  right_inv p := Path.ext (funext fun t ↦ along_ray g x p t PUnit.unit)

/-- **A whisker attached at a point remembers a path when its far endpoint is fixed.**
Attach the cone on one point to $X$ at $x$. Extend $g:X\to Y$ along the resulting
whisker by either of two paths from $g(x)$ to $y$. The extensions are homotopic fixing
$X$ and the far endpoint if and only if the paths are homotopic relative to both ends.

Source: Derived here as a marked case of the cone attachment in the problem posed as an
exercise in A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Exercise 26(a), p. 157. -/
theorem along_fixed_iff (p q : Path (g x) y) :
    (along g x p).val.hom.HomotopicRel (along g x q).val.hom
      (range (old (pointMap x)) ∪ {apex (pointMap x)}) ↔ p.Homotopic q := by
  rw [fixed_apex_iff]; constructor
  · rintro ⟨d, hd⟩
    refine ⟨{ toFun := fun z ↦ d.surface (z.1, z.2, PUnit.unit)
              continuous_toFun := d.surface.continuous.comp
                (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
              map_zero_left := fun t ↦ (d.start t _).trans (along_ray ..)
              map_one_left := fun t ↦ (d.finish t _).trans (along_ray ..)
              prop' := ?_ }⟩
    intro t s hs
    rcases hs with h | h
    · obtain rfl : s = 0 := h
      exact (d.base t _).trans p.source.symm
    · obtain rfl : s = 1 := h
      exact (d.top t _).trans ((hd t).trans ((along_apex g x p).trans p.target.symm))
  · rintro ⟨H⟩
    let d : Square (along g x p) (along g x q) :=
      { tip := (Path.refl y).cast (along_apex g x p) (along_apex g x q)
        surface := ⟨fun z ↦ H (z.1, z.2.1), H.continuous.comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))⟩
        start t _ := (H.apply_zero t).trans (along_ray ..).symm
        finish t _ := (H.apply_one t).trans (along_ray ..).symm
        base s _ := H.source s
        top s _ := H.target s }
    exact ⟨d, fun _ ↦ (along_apex g x p).symm⟩

/-- **A freely moving far endpoint erases the relative class of a whisker extension.**
An extension of $g$ along a whisker at $x$ following a path $p$ is homotopic, keeping
$X$ fixed, to the extension constant on the whisker. Going from the constant extension
to the given one, the far endpoint traces exactly $p$.

Source: Derived here for the question posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 26(a), p. 157. -/
theorem along_free (p : Path (g x) y) :
    ∃ H : Relative (along g x (.refl (g x))) (along g x p),
      ∀ s, H (s, apex (pointMap x)) = p s := by
  let d : Square (along g x (.refl (g x))) (along g x p) :=
    { tip := p.cast (along_apex ..) (along_apex ..)
      surface := ⟨fun z ↦ p (z.1 * z.2.1), p.continuous.comp
        (continuous_fst.mul (continuous_fst.comp continuous_snd))⟩
      start t a := by
        change p (0 * t) = _; rw [zero_mul, p.source]; exact (along_ray g x (.refl _) t a).symm
      finish t a := by
        change p (1 * t) = _; rw [one_mul]; exact (along_ray g x p t a).symm
      base s _ := by change p (s * 0) = g x; rw [mul_zero, p.source]
      top s _ := by simp }
  exact ⟨glueSquare d, fun s ↦ glueSquare_apex d s⟩

end Whisker
end ConeAttachment
