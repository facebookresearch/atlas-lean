/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.Topology.Category.TopCat.Monoidal

/-!
# Transport of actual fibers up to homotopy

A lifted base path takes the points of its starting fiber continuously to the ending fiber.
The resulting homotopy class is canonical even when lifts are not unique. It is compatible
with path composition, maps of fibrations, and homotopies of such maps.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.3,
  proof of Proposition 4.61, p. 405. Page numbers here are those of that edition.
* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
  Chapter 7, §6, pp. 53–55, for surjective fibrations in compactly generated spaces
  (Ch. 7, §1, p. 49). Here surjectivity is not required.
-/

public noncomputable section

open CategoryTheory ContinuousMap Set Topology
open scoped MonoidalCategory

universe u
namespace TopCat.FiberTransport

-- Quotient by ordinary homotopy (not by weak homotopy equivalence).
abbrev homotopyRel : HomRel TopCat.{u} := fun _ _ f g ↦ f.hom.Homotopic g.hom
instance instCongruenceHomotopyRel : Congruence homotopyRel.{u} where
  comp_left f _ _ h := h.comp (Homotopic.refl f.hom)
  comp_right g h := (Homotopic.refl g.hom).comp h
  equivalence := ⟨fun f ↦ Homotopic.refl f.hom, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

abbrev Ho := CategoryTheory.Quotient homotopyRel.{u}
abbrev toHo := CategoryTheory.Quotient.functor homotopyRel.{u}

variable {E B : TopCat.{u}} (p : E ⟶ B)
local notation "Fib(" p ", " b ")" => (p ⁻¹' {b})

private abbrev Data (p : E ⟶ B) := {z : E × C(unitInterval, B) // p z.1 = z.2 0}

-- Apply the homotopy lifting property once to the space of all compatible starting points
-- and paths. There is no regularity condition on the resulting lift of a constant path.
private theorem lifting (hp : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) p) :
    ∃ L : C(unitInterval × Data p, E),
    (∀ w, L (0, w) = w.val.1) ∧ ∀ t w, p (L (t, w)) = w.val.2 t := by
  let W := TopCat.of (Data p)
  let a : W ⟶ E := ofHom ⟨fun w ↦ w.val.1, continuous_fst.comp continuous_subtype_val⟩
  let h : W ⊗ I ⟶ B := ofHom ⟨fun z ↦ z.1.val.2 (I.homeomorph z.2), continuous_eval.comp
    ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      (I.homeomorph.continuous.comp continuous_snd))⟩
  have sq : CommSq a ι₀ p h := ⟨ConcreteCategory.hom_ext _ _ fun w ↦ w.2⟩
  have := hp W
  let L := sq.lift.hom.comp (⟨fun z ↦ (z.2, I.homeomorph.symm z.1),
    continuous_snd.prodMk (I.homeomorph.symm.continuous.comp continuous_fst)⟩ :
      C(unitInterval × W, (W ⊗ I : TopCat)))
  exact ⟨L, fun w ↦ ConcreteCategory.congr_hom sq.fac_left w,
    fun t w ↦ ConcreteCategory.congr_hom sq.fac_right (w, I.homeomorph.symm t)⟩

variable (hp : ∀ W : TopCat.{u}, HasLiftingProperty (TopCat.ι₀ (X := W)) p)
private def liftAll := (lifting p hp).choose
private theorem initial (w : Data p) : liftAll p hp (0, w) = w.val.1 :=
  (lifting p hp).choose_spec.1 w
private theorem projects (t : unitInterval) (w : Data p) : p (liftAll p hp (t, w)) = w.val.2 t :=
  (lifting p hp).choose_spec.2 t w

variable {a b c : B}
private def pack (γ : Path a b) : C(Fib(p, a), Data p) :=
  ⟨fun x ↦ ⟨(x.val, γ.toContinuousMap), x.2.trans γ.source.symm⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
private def liftingPath (γ : Path a b) : C(unitInterval × Fib(p, a), E) :=
  (liftAll p hp).comp ((ContinuousMap.id _).prodMap (pack p γ))
private theorem lift_zero (γ : Path a b) (x : Fib(p, a)) : liftingPath p hp γ (0, x) = x.val :=
  initial p hp _
private theorem lift_projects (γ : Path a b) (t : unitInterval) (x : Fib(p, a)) :
    p (liftingPath p hp γ (t, x)) = γ t := projects p hp _ _

-- The map itself depends on a lifting choice; the functor below uses its canonical class.
def endpoint (γ : Path a b) : C(Fib(p, a), Fib(p, b)) :=
  ⟨fun x ↦ ⟨liftingPath p hp γ (1, x), (lift_projects p hp γ 1 x).trans γ.target⟩,
    ((liftingPath p hp γ).continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

-- The representative is realized by a single continuous lift of the whole starting fiber.
theorem exists_lift_to_endpoint (γ : Path a b) :
    ∃ L : C(unitInterval × Fib(p, a), E), (∀ w, L (0, w) = w.val) ∧
      (∀ t w, p (L (t, w)) = γ t) ∧ ∀ w, L (1, w) = (endpoint p hp γ w).val :=
  ⟨liftingPath p hp γ, lift_zero p hp γ, lift_projects p hp γ, fun _ ↦ rfl⟩

private def rest (γ : Path a b) : C(unitInterval, C(unitInterval, B)) :=
  (⟨fun z : unitInterval × unitInterval ↦ γ ⟨min 1 ((z.1 : ℝ) + z.2),
    le_min zero_le_one (add_nonneg z.1.2.1 z.2.2.1), min_le_left ..⟩,
    γ.continuous.comp ((continuous_const.min ((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _)⟩ : C(_, B)).curry
private theorem rest_start (γ : Path a b) (t : unitInterval) : rest γ t 0 = γ t := by
  apply congrArg γ; apply Subtype.ext; change min 1 ((t : ℝ) + 0) = t; simp [min_eq_right t.2.2]
private theorem rest_end (γ : Path a b) (t : unitInterval) :
    rest γ t (unitInterval.symm t) = b := by
  refine Eq.trans ?_ γ.target; apply congrArg γ; apply Subtype.ext
  change min 1 ((t : ℝ) + (1 - t)) = 1; simp
private theorem rest_zero (γ : Path a b) : rest γ 0 = γ.toContinuousMap := by
  ext t; apply congrArg γ; apply Subtype.ext
  change min 1 (0 + (t : ℝ)) = t; simp [min_eq_right t.2.2]

-- For any lifted family, start afresh at its time-t point and lift the remaining path.
-- Read at duration 1-t: at t=1 this samples a constant-path lift only at time ZERO.
theorem endpoint_comp_homotopic {W : Type*} [TopologicalSpace W] (γ : Path a b)
    (f : C(W, Fib(p, a))) (g : C(W, Fib(p, b))) (H : C(unitInterval × W, E))
    (h₀ : ∀ w, H (0, w) = (f w).val) (h₁ : ∀ w, H (1, w) = (g w).val)
    (h : ∀ t w, p (H (t, w)) = γ t) : ((endpoint p hp γ).comp f).Homotopic g := by
  let k : C(unitInterval × W, Data p) := ⟨fun z ↦ ⟨(H z, rest γ z.1),
    (h z.1 z.2).trans (rest_start γ z.1).symm⟩,
    (H.continuous.prodMk ((rest γ).continuous.comp continuous_fst)).subtype_mk _⟩
  let K := (liftAll p hp).comp (((⟨unitInterval.symm, unitInterval.continuous_symm⟩ :
    C(unitInterval, unitInterval)).comp .fst).prodMk k)
  refine ⟨{ toFun z := ⟨K z, (projects p hp _ _).trans (rest_end γ z.1)⟩,
            continuous_toFun := K.continuous.subtype_mk _,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro w; apply Subtype.ext
    have he : k (0, w) = pack p γ (f w) := Subtype.ext (Prod.ext (h₀ w) (rest_zero γ))
    change liftAll p hp (unitInterval.symm 0, k (0, w)) = _; rw [unitInterval.symm_zero, he]; rfl
  · intro w; apply Subtype.ext; change liftAll p hp (unitInterval.symm 1, k (1, w)) = _
    rw [unitInterval.symm_one, initial]; exact h₁ w

theorem endpoint_congr {γ δ : Path a b} (h : γ.Homotopic δ) :
    (endpoint p hp γ).Homotopic (endpoint p hp δ) := by
  obtain ⟨A⟩ := h
  let k : C(unitInterval × Fib(p, a), Data p) := ⟨fun z ↦ ⟨(z.2.val, A.toHomotopy.curry z.1),
    z.2.2.trans (A.source z.1).symm⟩,
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (A.toHomotopy.curry.continuous.comp continuous_fst)).subtype_mk _⟩
  let H := (liftAll p hp).comp ((ContinuousMap.const _ 1).prodMk k)
  refine ⟨{ toFun z := ⟨H z, (projects p hp 1 _).trans (A.target z.1)⟩,
            continuous_toFun := H.continuous.subtype_mk _,
            map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro x; apply Subtype.ext; change liftAll p hp (1, k (0, x)) = _
    have he : k (0, x) = pack p γ x := Subtype.ext (Prod.ext rfl A.toHomotopy.curry_zero)
    rw [he]; rfl
  · intro x; apply Subtype.ext; change liftAll p hp (1, k (1, x)) = _
    have he : k (1, x) = pack p δ x := Subtype.ext (Prod.ext rfl A.toHomotopy.curry_one)
    rw [he]; rfl

private def lifted (γ : Path a b) : (subtypeVal Fib(p, a)).Homotopy
    ((subtypeVal Fib(p, b)).comp (endpoint p hp γ)) :=
  ⟨liftingPath p hp γ, lift_zero p hp γ, fun _ ↦ rfl⟩

theorem endpoint_id (b : B) : (endpoint p hp (Path.refl b)).Homotopic (.id _) :=
  endpoint_comp_homotopic p hp _ (.id _) (.id _) ((subtypeVal Fib(p, b)).comp .snd)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ w ↦ w.2)

theorem endpoint_trans (γ : Path a b) (δ : Path b c) :
    (endpoint p hp (γ.trans δ)).Homotopic ((endpoint p hp δ).comp (endpoint p hp γ)) := by
  let f := endpoint p hp γ
  let K := (lifted p hp γ).trans ((lifted p hp δ).compContinuousMap f)
  apply endpoint_comp_homotopic p hp _ (.id _) _ K.toContinuousMap K.apply_zero K.apply_one
  intro t w; change p (K (t, w)) = _
  rw [Path.trans_apply]; dsimp only [K]; rw [Homotopy.trans_apply]
  split_ifs <;> exact lift_projects p hp ..

-- Keep the chosen endpoint map as the forward map and use the reversed path for its inverse.
@[expose] def endpointEquiv (γ : Path a b) : HomotopyEquiv Fib(p, a) Fib(p, b) where
  toFun := endpoint p hp γ
  invFun := endpoint p hp γ.symm
  left_inv := (endpoint_trans p hp γ γ.symm).symm.trans
    ((endpoint_congr p hp (Path.Homotopic.trans_symm γ)).trans (endpoint_id p hp a))
  right_inv := (endpoint_trans p hp γ.symm γ).symm.trans
    ((endpoint_congr p hp (Path.Homotopic.symm_trans γ)).trans (endpoint_id p hp b))

abbrev mapClass {U V : TopCat.{u}} (f : C(U, V)) : toHo.obj U ⟶ toHo.obj V :=
  toHo.map (TopCat.ofHom f)
theorem mapClass_eq_of_homotopic {U V : TopCat.{u}} {f g : C(U, V)} (h : f.Homotopic g) :
    mapClass f = mapClass g :=
  CategoryTheory.Quotient.sound homotopyRel h

/-- **Transport of fibers is a functor on the fundamental groupoid.** A fibration $p:E\to B$
assigns to $b$ the actual fiber $p^{-1}(b)$ and to a path class from $a$ to $b$ the homotopy
class of the endpoint map of a lift starting at the inclusion of $p^{-1}(a)$. Homotopic paths
relative to their ends give the same morphism. The constant path acts by the identity, and
traversing two paths in succession composes their transports in the same order.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
author's revised online edition, Chapter 7, §6, construction on p. 53 and first theorem on
p. 54, for surjective fibrations in compactly generated spaces. Here the spaces are ordinary
topological spaces and the all-space homotopy lifting property suffices without surjectivity.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.3, proof of Proposition 4.61, p. 405, properties (a) and (b) for fiber
transport along paths. -/
@[expose] def functor : FundamentalGroupoid B ⥤ Ho.{u} where
  obj b := toHo.obj (TopCat.of Fib(p, b.as))
  map {a b} γ := _root_.Quotient.lift (fun g : Path a.as b.as ↦
    mapClass (U := TopCat.of Fib(p, a.as)) (V := TopCat.of Fib(p, b.as)) (endpoint p hp g))
    (fun _ _ h ↦ mapClass_eq_of_homotopic (endpoint_congr p hp h)) γ
  map_id b := mapClass_eq_of_homotopic (endpoint_id p hp b.as)
  map_comp := by rintro _ _ _ ⟨γ⟩ ⟨δ⟩; exact mapClass_eq_of_homotopic (endpoint_trans p hp γ δ)

-- Any continuous lift of the whole starting fiber represents the indicated morphism.
theorem functor_map_eq_of_lift (γ : Path a b) (g : C(Fib(p, a), Fib(p, b)))
    (L : C(unitInterval × Fib(p, a), E)) (h₀ : ∀ w, L (0, w) = w.val)
    (h₁ : ∀ w, L (1, w) = (g w).val) (h : ∀ t w, p (L (t, w)) = γ t) :
    (functor p hp).map (X := .mk a) (Y := .mk b) (.mk γ : Path.Homotopic.Quotient a b) =
      toHo.map (TopCat.ofHom g) :=
  mapClass_eq_of_homotopic (endpoint_comp_homotopic p hp γ (.id _) g L h₀ h₁ h)

/-- **Monodromy acts by homotopy classes of fiber self-equivalences.** At a point $b$ of
the base of a fibration, transporting around loops defines a group homomorphism from
$\pi_1(B,b)$ to the automorphisms of $p^{-1}(b)$ in the homotopy category. Product is
composition; reversing the loop gives the inverse automorphism.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
author's revised online edition, Chapter 7, §6, corollary on p. 54, for surjective fibrations
in compactly generated spaces. May uses the path components of the space of self-equivalences.
Here surjectivity is not required, and the target is the automorphism group in the quotient
by ordinary homotopy. -/
@[expose] def monodromy (b : B) : FundamentalGroup B b →* Aut (toHo.obj (TopCat.of Fib(p, b))) :=
  ((functor p hp).mapAut (.mk b)).comp <|
    (Aut.unitsEndEquivAut (FundamentalGroupoid.mk b)).toMonoidHom.comp
    (toUnits.toMonoidHom)

-- The automorphism is represented by the actual endpoint map, not just an abstract action.
theorem monodromy_hom (b : B) (γ : Path b b) :
    (monodromy p hp b (FundamentalGroup.fromPath (.mk γ))).asIso.hom =
      toHo.map (TopCat.ofHom (endpoint p hp γ)) := by rfl

variable {D A : TopCat.{u}} (q : D ⟶ A) (hq : ∀ W : TopCat.{u}, HasLiftingProperty (ι₀ (X := W)) q)

-- Restrict a map of total spaces to an actual fiber.
abbrev restrictMap (g : D ⟶ E) (f : A ⟶ B) (w : g ≫ p = q ≫ f) (a : A) :
    C(Fib(q, a), Fib(p, f a)) := ⟨fun z ↦ ⟨g z.val, (ConcreteCategory.congr_hom w z.val).trans
      (congrArg f (show q z.val = a from z.2))⟩,
    (g.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **A map of fibrations commutes with fiber transport up to homotopy.** A commutative
square from $q:D\to A$ to $p:E\to B$ induces a natural transformation on their fiber
transport functors. Its component at $a$ is restriction of the map $D\to E$ to the fiber
over $a$; the target transport uses the image of the base path under $A\to B$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
author's revised online edition, Chapter 7, §6, second theorem on pp. 54–55, for a square of
surjective fibrations in compactly generated spaces. Here the spaces are ordinary topological
spaces; neither projection needs to be surjective. -/
def naturality (g : D ⟶ E) (f : A ⟶ B) (w : g ≫ p = q ≫ f) :
    functor q hq ⟶ FundamentalGroupoid.map f.hom ⋙ functor p hp where
  app a := toHo.map (TopCat.ofHom (restrictMap p q g f w a.as))
  naturality := by
    rintro a b ⟨γ⟩
    apply mapClass_eq_of_homotopic; apply Homotopic.symm
    apply endpoint_comp_homotopic p hp (γ.map f.hom.continuous)
      (restrictMap p q g f w a.as) ((restrictMap p q g f w b.as).comp (endpoint q hq γ))
      (g.hom.comp (liftingPath q hq γ)) (fun z ↦ congrArg g (lift_zero q hq γ z)) (fun _ ↦ rfl)
    intro t z; exact (ConcreteCategory.congr_hom w _).trans (congrArg f (lift_projects q hq γ t z))

theorem naturality_app (g : D ⟶ E) (f : A ⟶ B) (w : g ≫ p = q ≫ f) (a : A) :
    (naturality p hp q hq g f w).app (.mk a) = toHo.map (ofHom (restrictMap p q g f w a)) := by
  rfl

/-- **A homotopy of maps of fibrations transports the fiber restrictions.** Suppose a
homotopy of total-space maps covers a homotopy of base-space maps. At each basepoint $a$,
postcomposing the initial fiber restriction with transport along the track of $a$ gives the
final restriction up to homotopy. The homotopy in this conclusion takes place in the final
fiber, not just in the ambient total space.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 7, §6, second diagram of the naturality theorem, pp. 54–55, for
surjective fibrations in compactly generated spaces. Here neither projection needs to be
surjective, and only the target projection needs the all-space homotopy lifting property. -/
theorem homotopy_naturality {g₀ g₁ : D ⟶ E} {f₀ f₁ : A ⟶ B}
    (w₀ : g₀ ≫ p = q ≫ f₀) (w₁ : g₁ ≫ p = q ≫ f₁) (G : g₀.hom.Homotopy g₁.hom)
    (F : f₀.hom.Homotopy f₁.hom) (over : ∀ t d, p (G (t, d)) = F (t, q d)) (a : A) :
    ((endpoint p hp (F.evalAt a)).comp (restrictMap p q g₀ f₀ w₀ a)).Homotopic
      (restrictMap p q g₁ f₁ w₁ a) := by
  apply endpoint_comp_homotopic p hp (F.evalAt a) (restrictMap p q g₀ f₀ w₀ a)
    (restrictMap p q g₁ f₁ w₁ a)
    (G.toContinuousMap.comp ((ContinuousMap.id unitInterval).prodMap (subtypeVal Fib(q, a))))
    (fun x ↦ G.apply_zero x.val) (fun x ↦ G.apply_one x.val)
  intro t x; exact (over t x.val).trans (congrArg (fun a ↦ F (t, a)) x.2)

-- For a covering the chosen endpoint agrees pointwise, not just up to homotopy, with
-- covering-space monodromy: the two lifts through each starting point are the same path.
theorem endpoint_eq_coveringMonodromy (cov : IsCoveringMap p) (γ : Path a b) (x : Fib(p, a)) :
    endpoint p hp γ x = cov.monodromy (.mk γ) x := by
  let l := (liftingPath p hp γ).comp ((ContinuousMap.id unitInterval).prodMk (.const _ x))
  apply Subtype.ext
  exact (cov.monodromy_eq_apply_one (Γ := l) (funext fun t ↦ lift_projects p hp γ t x)
    (lift_zero p hp γ x)).symm

end TopCat.FiberTransport
