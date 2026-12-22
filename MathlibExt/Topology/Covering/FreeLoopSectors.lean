/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.CompactOpen
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.FundamentalGroupIso
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PathTransportNaturality
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.PiOneMapComposition
public import MathlibExt.Topology.Covering.Lemmas
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Tactic

/-! # Sectors of free loops in a quotient covering

Lifting a parametrized loop remembers where its endpoint lies relative to its initial lift.
Its conjugacy class cuts out an open and closed sector of the compact-open
loop space. For affine actions on real vector spaces, each sector deforms onto the space of
straight loops, without moving the initial point downstairs.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author’s
  online edition. The free-homotopy/conjugacy bijection is posed as an exercise in §1.1,
  Exercise 6, p. 38. Proposition 1.40, §1.3, pp. 72–73 is background on covering actions.
-/

public section

noncomputable section

open Function Set Topology ContinuousMap
open scoped unitInterval ContinuousMap

namespace LoopSector

abbrev Loop (X : Type*) [TopologicalSpace X] :=
  { f : C(I, X) // f 0 = f 1 }

abbrev eval {X : Type*} [TopologicalSpace X] : C(Loop X, X) :=
  ⟨fun a ↦ a.val 0, (continuous_eval_const _).comp continuous_subtype_val⟩

variable {E B G : Type*} [TopologicalSpace E] [TopologicalSpace B] [Group G] [MulAction G E]
    {p : E → B}

/-! ## Varying the initial lift continuously -/

private abbrev Port (p : E → B) :=
  Function.Pullback (eval (X := B)) p

private def family : C(I × Port p, B) :=
  ⟨fun z ↦ z.2.fst.val z.1,
    continuous_eval.comp
      ((continuous_subtype_val.comp
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        continuous_fst)⟩

private def start : C(Port p, E) :=
  ⟨Function.Pullback.snd, continuous_snd.comp continuous_subtype_val⟩

private lemma initial (z : Port p) : family (0, z) = p (start z) :=
  z.property

private def L (hp : IsCoveringMap p) : C(Port p, C(I, E)) :=
  (hp.liftHomotopy family start initial).comp
      (ContinuousMap.snd.prodMk ContinuousMap.fst) |>.curry

private lemma L_zero (hp : IsCoveringMap p) (z : Port p) : L hp z 0 = z.snd :=
  hp.liftHomotopy_zero family start initial z

private lemma L_proj (hp : IsCoveringMap p) (z : Port p) (t : I) :
    p (L hp z t) = z.fst.val t :=
  congrFun (hp.liftHomotopy_lifts family start initial) (t, z)

private def withStart (z : Port p) (e : E) (h : p e = p z.snd) : Port p :=
  ⟨(z.fst, e), z.property.trans h.symm⟩

private lemma translated (hp : IsQuotientCoveringMap p G) (z : Port p) (h : G) (t : I) :
    L hp.isCoveringMap (withStart z (h • z.snd) (hp.map_smul h)) t =
      h • L hp.isCoveringMap z t := by
  let _ := hp.toContinuousConstSMul
  apply
    congrFun
      (hp.isCoveringMap.eq_of_comp_eq (L hp.isCoveringMap _).continuous
        ((continuous_const_smul h).comp (L hp.isCoveringMap z).continuous) _ 0 _)
  · funext t
    exact (L_proj ..).trans ((hp.map_smul h).trans (L_proj hp.isCoveringMap z t)).symm
  · rw [L_zero]; change _ = h • (L hp.isCoveringMap z) 0; rw [L_zero]; rfl

private def terminalPoint (hp : IsCoveringMap p) (z : Port p) : p ⁻¹' {p z.snd} :=
  ⟨L hp z 1, (L_proj hp z 1).trans (z.fst.property.symm.trans z.property)⟩

def element (hp : IsQuotientCoveringMap p G) (z : Function.Pullback (eval (X := B)) p) : G :=
  hp.fiberEquivGroup ⟨z.snd, rfl⟩ (terminalPoint hp.isCoveringMap z)

private lemma el_spec (hp : IsQuotientCoveringMap p G) (z : Port p) :
    element hp z • z.snd = L hp.isCoveringMap z 1 :=
  hp.fiberEquivGroup_smul_self (e' := terminalPoint hp.isCoveringMap z) ⟨z.snd, rfl⟩

private lemma el_iff (hp : IsQuotientCoveringMap p G) (z : Port p) (g : G) :
    element hp z = g ↔ L hp.isCoveringMap z 1 = g • z.snd := by
  exact hp.fiberEquivGroup_eq_iff ⟨z.snd, rfl⟩ (terminalPoint hp.isCoveringMap z) g

private lemma tag_conj (hp : IsQuotientCoveringMap p G) (z : Port p) (h : G) :
    element hp (withStart z (h • z.snd) (hp.map_smul h)) = h * element hp z * h⁻¹ := by
  apply (el_iff hp _ _).mpr; rw [translated hp, ← el_spec hp z]
  change _ = (_ * _ * _) • (h • z.snd); simp [mul_smul]

private lemma open_tag (hp : IsQuotientCoveringMap p G) (g : G) :
    IsOpen {z | element hp z = g} := by
  let _ := hp.toContinuousConstSMul
  simp_rw [el_iff]
  apply
    hp.isCoveringMap.isLocalHomeomorph.isLocallyInjective.isOpen_eqLocus
      ((continuous_eval_const (1 : I)).comp (L hp.isCoveringMap).continuous)
      ((continuous_const_smul g).comp start.continuous)
  funext z
  exact
    (L_proj ..).trans ((z.fst.property.symm.trans z.property).trans (hp.map_smul g).symm)

private def anyStart (hp : IsQuotientCoveringMap p G) (a : Loop B) : Port p :=
  ⟨(a, (hp.surjective (eval a)).choose), (hp.surjective (eval a)).choose_spec.symm⟩

def label (hp : IsQuotientCoveringMap p G) (a : Loop B) : ConjClasses G :=
  ConjClasses.mk (element hp (anyStart hp a))

lemma label_lift (hp : IsQuotientCoveringMap p G)
    (z : Function.Pullback (eval (X := B)) p) :
    label hp z.fst = ConjClasses.mk (element hp z) := by
  let w := anyStart hp z.fst
  obtain ⟨h, he⟩ := hp.apply_eq_iff_mem_orbit.mp (z.property.symm.trans w.property)
  have eq : z = withStart w (h • w.snd) (hp.map_smul h) :=
    Subtype.ext (Prod.ext rfl he.symm)
  change ConjClasses.mk (element hp w) = _; apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  apply isConj_iff.mpr
  exact ⟨h, (tag_conj hp w h).symm.trans (congrArg (element hp) eq.symm)⟩

private def graph : { z : Loop B × B // eval z.1 = z.2 } ≃ₜ Loop B where
  toFun z := z.val.1
  invFun a := ⟨(a, eval a), rfl⟩
  left_inv z := Subtype.ext (Prod.ext rfl z.property)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk eval.continuous).subtype_mk _

private lemma port_cover (hp : IsCoveringMap p) :
    IsCoveringMap (Function.Pullback.fst (f := eval (X := B)) (g := p)) :=
  (((Homeomorph.refl (Loop B)).isCoveringMap.prodMap hp).restrictPreimage
        {z | eval z.1 = z.2}).homeomorph_comp
    graph

private lemma port_open (hp : IsQuotientCoveringMap p G) :
    IsOpenQuotientMap (Function.Pullback.fst (f := eval (X := B)) (g := p)) :=
  ⟨fun a ↦ ⟨anyStart hp a, rfl⟩, (port_cover hp.isCoveringMap).continuous,
    (port_cover hp.isCoveringMap).isOpenMap⟩

/-- **Conjugacy of the endpoint transformation is locally constant on free loops.**

Let $p:E\to B$ be a quotient covering for a left action of a group $G$. Give the space of
parametrized free loops $a:[0,1]\to B$ its compact-open subspace topology. For a lift of $a$
starting at $e$, let $g$ be the unique element taking $e$ to its endpoint. The conjugacy class
of $g$ is independent of the chosen lift and varies locally constantly with $a$. This does not
require a universal cover or connectedness of $E$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
theorem label_locallyConstant (hp : IsQuotientCoveringMap p G) :
    IsLocallyConstant (label hp) := by
  apply IsLocallyConstant.iff_isOpen_fiber.mpr; intro c
  apply (port_open hp).isQuotientMap.isCoinducing.isOpen_preimage.mp
  have eq :
    Function.Pullback.fst (f := eval (X := B)) (g := p) ⁻¹' ((label hp) ⁻¹' { c }) =
      ⋃ (g : G) (_ : ConjClasses.mk g = c), {z | element hp z = g} :=
    by ext z; change label hp z.fst = c ↔ _; rw [label_lift]; simp
  rw [eq]; exact isOpen_iUnion fun g ↦ isOpen_iUnion fun _ ↦ open_tag hp g

/-! ## Paths with prescribed endpoint transformation -/

abbrev Twisted (E : Type*) [TopologicalSpace E] {G : Type*} [Group G] [MulAction G E]
    (g : G) :=
  { a : C(I, E) // a 1 = g • a 0 }

abbrev Sector (hp : IsQuotientCoveringMap p G) (g : G) :=
  { a : Loop B // label hp a = ConjClasses.mk g }

lemma sector_clopen (hp : IsQuotientCoveringMap p G) (g : G) :
    IsClopen {a | label hp a = ConjClasses.mk g} :=
  (label_locallyConstant hp).isClopen_fiber _

private def project (hp : IsQuotientCoveringMap p G) {g : G} (a : Twisted E g) : Loop B :=
  ⟨(⟨p, hp.continuous⟩ : C(E, B)).comp a.val, by
    change p (a.val 0) = p (a.val 1)
    rw [a.property, hp.map_smul]⟩

private lemma project_cont (hp : IsQuotientCoveringMap p G) (g : G) :
    Continuous (project hp (g := g)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact
    hp.continuous.comp
      (continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

private abbrev PortAt (hp : IsQuotientCoveringMap p G) (g : G) :=
  { z : Port p // element hp z = g }

private def atMap (hp : IsQuotientCoveringMap p G) {g : G} (a : Twisted E g) : Port p :=
  ⟨(project hp a, a.val 0), rfl⟩

private lemma lift_at (hp : IsQuotientCoveringMap p G) {g : G} (a : Twisted E g) :
    L hp.isCoveringMap (atMap hp a) = a.val := by
  apply ContinuousMap.coe_injective
  apply
    hp.isCoveringMap.eq_of_comp_eq ((L hp.isCoveringMap) (atMap hp a)).continuous
      a.val.continuous _ 0 (L_zero ..)
  exact funext fun t ↦ L_proj hp.isCoveringMap (atMap hp a) t

private def portChart (hp : IsQuotientCoveringMap p G) (g : G) : Twisted E g ≃ₜ PortAt hp g where
  toFun a := ⟨atMap hp a, (el_iff hp _ _).mpr (by rw [lift_at]; exact a.property)⟩
  invFun
    z := ⟨L hp.isCoveringMap z.val, by rw [L_zero]; exact (el_iff hp _ _).mp z.property⟩
  left_inv a := Subtype.ext (lift_at ..)
  right_inv
    z := by
    apply Subtype.ext; apply Subtype.ext; refine Prod.ext ?_ (L_zero ..)
    apply Subtype.ext; apply ContinuousMap.ext; intro t
    exact L_proj hp.isCoveringMap z.val t
  continuous_toFun := by
    apply Continuous.subtype_mk; apply Continuous.subtype_mk
    exact (project_cont hp g).prodMk ((continuous_eval_const _).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (L hp.isCoveringMap).continuous.comp continuous_subtype_val

def forgetStart (hp : IsQuotientCoveringMap p G) {g : G} (a : Twisted E g) : Sector hp g :=
  ⟨project hp a,
    (label_lift hp (atMap hp a)).trans
      (congrArg ConjClasses.mk (portChart hp g a).property)⟩

private lemma surj_start (hp : IsQuotientCoveringMap p G) (g : G) :
    Surjective (forgetStart hp (g := g)) := by
  intro a; let z := anyStart hp a.val
  have eq : ConjClasses.mk (element hp z) = ConjClasses.mk g := a.property
  obtain ⟨h, he⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp eq)
  let w : PortAt hp g :=
    ⟨withStart z (h • z.snd) (hp.map_smul h), (tag_conj hp z h).trans he⟩
  refine ⟨(portChart hp g).symm w, Subtype.ext ?_⟩
  exact congrArg (fun z : PortAt hp g ↦ z.val.fst) ((portChart hp g).apply_symm_apply w)

private lemma open_start (hp : IsQuotientCoveringMap p G) (g : G) :
    IsOpenQuotientMap (forgetStart hp (g := g)) := by
  have h :
    IsOpenMap
      (Function.Pullback.fst (f := eval (X := B)) (g := p) ∘
        ((↑) : PortAt hp g → Port p)) :=
    (port_open hp).isOpenMap.comp (open_tag hp g).isOpenMap_subtype_val
  have ho : IsOpenMap (project hp (g := g)) := h.comp (portChart hp g).isOpenMap
  exact
    ⟨surj_start hp g, (project_cont hp g).subtype_mk _,
      ho.codRestrict (s := {a | label hp a = ConjClasses.mk g})
        (fun a ↦ (forgetStart hp a).property)⟩

local notation:max "TwistedQuotient" E:arg g:arg =>
  MulAction.orbitRel.Quotient (Subgroup.centralizer {g}) (Twisted E g)

section Action
variable [ContinuousConstSMul G E]

scoped instance centralAction (g : G) : MulAction (Subgroup.centralizer { g }) (Twisted E g) where
  smul h
    a :=
    ⟨⟨fun t ↦ h.val • a.val t, (continuous_const_smul _).comp a.val.continuous⟩, by
      change h.val • a.val 1 = g • (h.val • a.val 0)
      rw [a.property, ← mul_smul, ← mul_smul,
        (Subgroup.mem_centralizer_singleton_iff.mp h.property).eq]⟩
  one_smul a := Subtype.ext (ContinuousMap.ext fun t ↦ one_smul G (a.val t))
  mul_smul h k a := Subtype.ext (ContinuousMap.ext fun t ↦ mul_smul h.val k.val (a.val t))

scoped instance central_cont (g : G) :
    ContinuousConstSMul (Subgroup.centralizer { g }) (Twisted E g) :=
  ⟨fun h ↦ by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact
      (continuous_const_smul h.val).comp
        (continuous_eval.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))⟩

private lemma same_proj (hp : IsQuotientCoveringMap p G) {g : G} (a b : Twisted E g) :
    forgetStart hp a = forgetStart hp b ↔
      a ∈ MulAction.orbit (Subgroup.centralizer { g }) b := by
  constructor
  · intro e
    have he (t : I) : p (a.val t) = p (b.val t) :=
      congrArg (fun l : Sector hp g ↦ l.val.val t) e
    obtain ⟨h, hh⟩ := hp.apply_eq_iff_mem_orbit.mp (he 0)
    have ext : (fun t ↦ h • b.val t) = a.val :=
      hp.isCoveringMap.eq_of_comp_eq ((continuous_const_smul h).comp b.val.continuous)
        a.val.continuous (funext fun t ↦ (hp.map_smul h).trans (he t).symm) 0 hh
    have comm : h * g = g * h := by
      let _ := hp.isCancelSMul
      change h • b.val 0 = a.val 0 at hh; apply IsCancelSMul.right_cancel' _ _ (b.val 0)
      rw [mul_smul, mul_smul, hh, ← a.property, ← b.property]; exact congrFun ext 1
    exact
      ⟨⟨h, Subgroup.mem_centralizer_singleton_iff.mpr comm⟩,
        Subtype.ext (ContinuousMap.ext (congrFun ext))⟩
  · rintro ⟨h, rfl⟩; apply Subtype.ext; apply Subtype.ext; apply ContinuousMap.ext; intro t
    exact hp.map_smul h.val

/-- **A free-loop sector is the twisted path space modulo the centralizer.**

Let $p:E\to B$ be a quotient covering for a left action of $G$. Fix $g\in G$ and write
$P_g(E)$ for the compact-open space of continuous paths satisfying $a(1)=g\cdot a(0)$. The
quotient of $P_g(E)$ by the pointwise action of the centralizer $C_G(g)$ is homeomorphic to
the subspace of free loops in $B$ whose endpoint transformation is conjugate to $g$. The map
sends the class of a path to its projection, with the original time parametrization. This
sector is open and closed, but it need not be a single path component.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
def sectorHomeomorph (hp : IsQuotientCoveringMap p G) (g : G) :
    TwistedQuotient E g ≃ₜ Sector hp g := by
  let F : TwistedQuotient E g → Sector hp g :=
    Quotient.lift (forgetStart hp) (fun a b h ↦ (same_proj hp a b).mpr h)
  have hq : IsQuotientMap F :=
    isQuotientMap_quotient_mk'.of_comp_isQuotientMap (open_start hp g).isQuotientMap
  have hi : Injective F := by
    rintro ⟨a⟩ ⟨b⟩ h; exact Quotient.sound ((same_proj hp a b).mp h)
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hq, hi⟩).homeomorph F

lemma sector_mk (hp : IsQuotientCoveringMap p G) (g : G) (a : Twisted E g) :
    sectorHomeomorph hp g (Quotient.mk _ a) = forgetStart hp a := by rfl

end Action


/-! ## Pointwise affine interpolation -/

local notation:max "StartQuotient" V:arg g:arg =>
  MulAction.orbitRel.Quotient (Subgroup.centralizer {g}) V

section Affine
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
variable [MulAction G V] [ContinuousConstSMul G V] {q : V → B}

private abbrev line (a b : V) (t : I) :=
  AffineMap.lineMap a b (t : ℝ)

private lemma line_cont : Continuous fun z : (V × V) × I ↦ line z.1.1 z.1.2 z.2 := by
  simp only [line, AffineMap.lineMap_apply_module]; fun_prop

private def segment (g : G) (v : V) : Twisted V g :=
  ⟨⟨line v (g • v),
      line_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)⟩,
    by change line v (g • v) 1 = g • line v (g • v) 0; simp [line]⟩

private lemma segment_cont (g : G) : Continuous (segment (V := V) g) := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  exact
    line_cont.comp
      ((continuous_fst.prodMk ((continuous_const_smul g).comp continuous_fst)).prodMk
        continuous_snd)

omit [ContinuousConstSMul G V] in
private lemma seg_start (g : G) (v : V) : (segment g v).val 0 = v := by
  change AffineMap.lineMap v (g • v) (0 : ℝ) = _; simp

variable (aff : ∀ h : G, ∃ A : V →ᵃ[ℝ] V, ∀ v, A v = h • v)
omit [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] [ContinuousConstSMul G V] in
include aff in
private lemma map_line (h : G) (a b : V) (t : I) :
    h • line a b t = line (h • a) (h • b) t := by
  obtain ⟨A, hA⟩ := aff h
  simp only [← hA, line, AffineMap.apply_lineMap]

include aff in
private lemma seg_smul {g : G} (h : Subgroup.centralizer { g }) (v : V) :
    segment g (h.val • v) = h • segment g v := by
  apply Subtype.ext; apply ContinuousMap.ext; intro t
  change line (h.val • v) (g • (h.val • v)) t = h.val • line v (g • v) t
  rw [map_line aff, ← mul_smul, ← mul_smul,
    (Subgroup.mem_centralizer_singleton_iff.mp h.property).eq]

private def blend (g : G) (s : I) (a : Twisted V g) : Twisted V g := by
  let b : C(I, V) :=
    ⟨fun t ↦ line (a.val t) ((segment g (a.val 0)).val t) s,
      line_cont.comp
        ((a.val.continuous.prodMk (segment g (a.val 0)).val.continuous).prodMk
          continuous_const)⟩
  refine ⟨b, ?_⟩
  change
    line (a.val 1) ((segment g (a.val 0)).val 1) s =
      g • line (a.val 0) ((segment g (a.val 0)).val 0) s
  rw [a.property, (segment g _).property, map_line aff]

private lemma blend_cont (g : G) :
    Continuous (fun z : I × Twisted V g ↦ blend aff g z.1 z.2) := by
  apply Continuous.subtype_mk; apply ContinuousMap.continuous_of_continuous_uncurry
  let e : C(Twisted V g, V) :=
    ⟨fun a ↦ a.val 0, (continuous_eval_const _).comp continuous_subtype_val⟩
  have h : Continuous (fun a : Twisted V g ↦ (segment g (e a)).val) :=
    continuous_subtype_val.comp ((segment_cont g).comp e.continuous)
  exact
    line_cont.comp
      ((continuous_eval.comp
              ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
                continuous_snd) |>.prodMk
            (continuous_eval.comp
              ((h.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))).prodMk
        (continuous_fst.comp continuous_fst))

private lemma blend_smul {g : G} (h : Subgroup.centralizer { g }) (a : Twisted V g)
    (s : I) : blend aff g s (h • a) = h • blend aff g s a := by
  apply Subtype.ext; apply ContinuousMap.ext; intro t
  change line (h.val • a.val t) ((segment g (h.val • a.val 0)).val t) s = h.val • line _ _ s
  rw [seg_smul aff, map_line aff]; rfl

private abbrev startClass {g : G} (v : V) : StartQuotient V g :=
  Quotient.mk _ v

private abbrev pathClass {g : G} (a : Twisted V g) : TwistedQuotient V g :=
  Quotient.mk _ a

private def readStart (g : G) : C(TwistedQuotient V g, StartQuotient V g) where
  toFun :=
    Quotient.lift (fun a ↦ startClass (a.val 0))
      (fun _ _ ⟨h, e⟩ ↦ Quotient.sound ⟨h, congrArg (fun a : Twisted V g ↦ a.val 0) e⟩)
  continuous_toFun :=
    continuous_quot_lift _
      (continuous_quotient_mk'.comp ((continuous_eval_const _).comp continuous_subtype_val))

private def writeStart (g : G) : C(StartQuotient V g, TwistedQuotient V g) where
  toFun :=
    Quotient.lift (fun v ↦ pathClass (segment g v))
      (fun _ v ⟨h, he⟩ ↦
        Quotient.sound ⟨h, (seg_smul aff h v).symm.trans (congrArg (segment g) he)⟩)
  continuous_toFun := continuous_quot_lift _ (continuous_quotient_mk'.comp (segment_cont g))

private lemma read_write (g : G) (z : StartQuotient V g) :
    readStart g (writeStart aff g z) = z := by
  induction z using Quotient.inductionOn with
  | _ v => exact congrArg (startClass (g := g)) (seg_start g v)

private def move (g : G) : C(I × Twisted V g, TwistedQuotient V g) :=
  ⟨fun z ↦ pathClass (blend aff g z.1 z.2), continuous_quotient_mk'.comp (blend_cont aff g)⟩

private def pairQ (g : G) : C(I × Twisted V g, I × TwistedQuotient V g) :=
  ⟨Prod.map id (pathClass (g := g)), continuous_id.prodMap continuous_quotient_mk'⟩

omit [AddCommGroup V] [Module ℝ V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] in
private lemma pairQ_quot (g : G) : IsQuotientMap (pairQ (V := V) g) :=
  (IsOpenQuotientMap.id.prodMap MulAction.isOpenQuotientMap_quotientMk).isQuotientMap

private lemma move_factors (g : G) : FactorsThrough (move aff g) (pairQ g) := by
  rintro ⟨s, a⟩ ⟨t, b⟩ h; obtain rfl : s = t := congrArg Prod.fst h
  obtain ⟨k, hk⟩ :=
    Quotient.exact (show pathClass a = pathClass b from congrArg Prod.snd h)
  apply Quotient.sound
  exact ⟨k, (blend_smul aff k b s).symm.trans (congrArg (blend aff g s) hk)⟩

private def straighten (g : G) : C(I × TwistedQuotient V g, TwistedQuotient V g) :=
  (pairQ_quot g).lift (move aff g) (move_factors aff g)

private lemma straighten_mk (g : G) (t : I) (a : Twisted V g) :
    straighten aff g (t, pathClass a) = pathClass (blend aff g t a) :=
  DFunLike.congr_fun ((pairQ_quot g).lift_comp (move aff g) (move_factors aff g)) (t, a)

private lemma first (g : G) (z : TwistedQuotient V g) : straighten aff g (0, z) = z := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rw [show straighten aff g (0, Quotient.mk _ a) = _ from straighten_mk ..]
    apply congrArg (pathClass (g := g)); apply Subtype.ext; apply ContinuousMap.ext
    intro t; change AffineMap.lineMap _ _ (0 : ℝ) = _; simp

private lemma last (g : G) (z : TwistedQuotient V g) :
    straighten aff g (1, z) = writeStart aff g (readStart g z) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rw [show straighten aff g (1, Quotient.mk _ a) = _ from straighten_mk ..]
    apply congrArg (pathClass (g := g)); apply Subtype.ext; apply ContinuousMap.ext
    intro t; change AffineMap.lineMap _ _ (1 : ℝ) = _; simp

end Affine

lemma same_label_of_joined (hp : IsQuotientCoveringMap p G) {a b : Loop B}
    (h : Joined a b) : label hp a = label hp b := by
  obtain ⟨c⟩ := h
  have e :=
    ((label_locallyConstant hp).comp_continuous c.continuous).apply_eq_of_preconnectedSpace
      0 1
  change label hp (c 0) = label hp (c 1) at e; simpa using e

lemma label_of_twisted (hp : IsQuotientCoveringMap p G) (g : G) (a : Twisted E g) :
    label hp (forgetStart hp a).val = ConjClasses.mk g :=
  (forgetStart hp a).property

lemma forgetStart_apply (hp : IsQuotientCoveringMap p G) {g : G} (a : Twisted E g) (t : I) :
    (forgetStart hp a).val.val t = p (a.val t) := by rfl

lemma element_of_lift (hp : IsQuotientCoveringMap p G) (a : Loop B) (c : C(I, E))
    (h : ∀ t, p (c t) = a.val t) (g : G) :
    element hp (⟨(a, c 0), (h 0).symm⟩) = g ↔ c 1 = g • c 0 := by
  let z : Port p := ⟨(a, c 0), (h 0).symm⟩
  have e : L hp.isCoveringMap z = c :=
    ContinuousMap.coe_injective <|
      hp.isCoveringMap.eq_of_comp_eq (L hp.isCoveringMap z).continuous c.continuous
        (funext fun t ↦ (L_proj _ z t).trans (h t).symm) 0 (L_zero ..)
  rw [el_iff]; change (L hp.isCoveringMap z) 1 = _ ↔ _; rw [e]; rfl

/-! ## The straight-loop subspace -/

section Real
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
variable [MulAction G V] [ContinuousConstSMul G V] {q : V → B}
variable (hp : IsQuotientCoveringMap q G)
    (aff : ∀ h : G, ∃ A : V →ᵃ[ℝ] V, ∀ v, A v = h • v)

def startOrbit (g : G) : C(Sector hp g, StartQuotient V g) :=
  (readStart g).comp ⟨(sectorHomeomorph hp g).symm, (sectorHomeomorph hp g).symm.continuous⟩

def straightLoop (g : G) : C(StartQuotient V g, Sector hp g) :=
  (⟨sectorHomeomorph hp g, (sectorHomeomorph hp g).continuous⟩ : C(_, _)).comp
    (writeStart aff g)

lemma start_straight (g : G) (z : StartQuotient V g) :
    startOrbit hp g (straightLoop hp aff g z) = z := by
  change readStart g ((sectorHomeomorph hp g).symm (sectorHomeomorph hp g _)) = _
  rw [Homeomorph.symm_apply_apply]; exact read_write aff g z

lemma straight_embedding (g : G) : IsEmbedding (straightLoop hp aff g) :=
  (show LeftInverse (startOrbit hp g) (straightLoop hp aff g) from start_straight hp aff g)
    |>.isEmbedding (startOrbit hp g).continuous (straightLoop hp aff g).continuous

private def run (g : G) : C(I × Sector hp g, Sector hp g) :=
  ⟨fun z ↦ sectorHomeomorph hp g (straighten aff g (z.1, (sectorHomeomorph hp g).symm z.2)),
    (sectorHomeomorph hp g).continuous.comp
      ((straighten aff g).continuous.comp
        (continuous_fst.prodMk
          ((sectorHomeomorph hp g).symm.continuous.comp continuous_snd)))⟩

def deformation (g : G) :
    (ContinuousMap.id (Sector hp g)).Homotopy
      ((straightLoop hp aff g).comp (startOrbit hp g)) where
  toContinuousMap := run hp aff g
  map_zero_left z := by
    change sectorHomeomorph hp g (straighten aff g (0, _)) = _
    rw [first, (sectorHomeomorph hp g).apply_symm_apply]; rfl
  map_one_left z := by change sectorHomeomorph hp g (straighten aff g (1, _)) = _; rw [last]; rfl

lemma deformation_lift (g : G) (s t : I) (a : Twisted V g) :
    (deformation hp aff g (s, forgetStart hp a)).val.val t =
      q
        (AffineMap.lineMap (a.val t) (AffineMap.lineMap (a.val 0) (g • a.val 0) (t : ℝ))
          (s : ℝ)) := by
  have he : (sectorHomeomorph hp g).symm (forgetStart hp a) = pathClass a := by
    rw [← sector_mk hp g a]; exact (sectorHomeomorph hp g).symm_apply_apply _
  change
    (sectorHomeomorph hp g
            (straighten aff g (s, (sectorHomeomorph hp g).symm (forgetStart hp a)))).val.val
        t =
      _
  rw [he, straighten_mk]; rfl

lemma deformation_over (g : G) (s : I) (z : Sector hp g) :
    eval (deformation hp aff g (s, z)).val = eval z.val := by
  obtain ⟨a, rfl⟩ := (open_start hp g).surjective z
  change (deformation hp aff g (s, forgetStart hp a)).val.val 0 = q (a.val 0)
  rw [deformation_lift]; simp

lemma straight_at (g : G) (v : V) (t : I) :
    (straightLoop hp aff g (Quotient.mk _ v)).val.val t =
      q (AffineMap.lineMap v (g • v) (t : ℝ)) := by rfl

lemma deformation_fixed (g : G) (s : I) (z : StartQuotient V g) :
    deformation hp aff g (s, straightLoop hp aff g z) = straightLoop hp aff g z := by
  induction z using Quotient.inductionOn with
  | _ v =>
    apply Subtype.ext; apply Subtype.ext; apply ContinuousMap.ext; intro t
    change (deformation hp aff g (s, forgetStart hp (segment g v))).val.val t = _
    rw [deformation_lift, seg_start, straight_at]
    change q (line (line v (g • v) t) (line v (g • v) t) s) = _; simp [line]

/-- **Affine free-loop sectors retract to projected straight segments.**

Let a group $G$ act by continuous affine transformations on a real topological vector space
$V$, and let $p:V\to B$ be a quotient covering for this action. For any $g\in G$, the sector
of free loops with endpoint class $[g]$ strongly deformation retracts onto the loops obtained
by projecting the segment from $v$ to $g\cdot v$. This straight-loop subspace is parametrized
homeomorphically by $V/C_G(g)$. Throughout the deformation the value of the loop at time zero
stays fixed in $B$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
def straightening (g : G) :
    (ContinuousMap.id (Sector hp g)).HomotopyWith ((straightLoop hp aff g).comp (startOrbit hp g))
      (fun f ↦ (∀ z, eval (f z).val = eval z.val) ∧
        ∀ z ∈ range (straightLoop hp aff g), f z = z) where
  toHomotopy := deformation hp aff g
  prop' t := ⟨deformation_over hp aff g t, fun _ ⟨v, hv⟩ ↦ hv ▸ deformation_fixed hp aff g t v⟩

def affineEquiv (g : G) : Sector hp g ≃ₕ StartQuotient V g where
  toFun := startOrbit hp g
  invFun := straightLoop hp aff g
  left_inv := ⟨(deformation hp aff g).symm⟩
  right_inv := by
    rw [show (startOrbit hp g).comp (straightLoop hp aff g) = ContinuousMap.id _ from
        ContinuousMap.ext (start_straight hp aff g)]

include aff in
lemma pathConnected_sector (g : G) : PathConnectedSpace (Sector hp g) := by
  let r := startOrbit hp g; let i := straightLoop hp aff g; let D := deformation hp aff g
  have : PathConnectedSpace (StartQuotient V g) :=
    (show Surjective (startClass (V := V) (g := g)) from
          Quotient.mk_surjective).pathConnectedSpace
      continuous_quotient_mk'
  refine ⟨⟨i (startClass 0)⟩, fun a b ↦ ?_⟩
  have pa : Joined a (i (r a)) := ⟨D.evalAt a⟩; have pb : Joined b (i (r b)) := ⟨D.evalAt b⟩
  exact (pa.trans ((PathConnectedSpace.joined (r a) (r b)).map i.continuous)).trans pb.symm

include aff in
/-- **Conjugacy classes index the path components of free loops for affine covering actions.**

Let $G$ act by continuous affine transformations on a real topological vector space $V$,
giving a quotient covering $V\to B$. Two parametrized free loops in $B$ are joined by a path
in the compact-open loop space if and only if their lifted endpoint transformations are
conjugate in $G$. Every conjugacy class occurs. No such equality of sectors and path
components is asserted for a general quotient covering.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
theorem joined_iff (a b : Loop B) : Joined a b ↔ label hp a = label hp b := by
  refine ⟨same_label_of_joined hp, fun h ↦ ?_⟩; let g := element hp (anyStart hp a)
  have : PathConnectedSpace (Sector hp g) := pathConnected_sector hp aff g
  exact
    (PathConnectedSpace.joined (⟨a, rfl⟩ : Sector hp g) ⟨b, h.symm⟩).map
      continuous_subtype_val

end Real


/-! ## Evaluation on fundamental groups -/

section Centralizer
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
variable [MulAction G V] [ContinuousConstSMul G V] {q : V → B}
variable (hp : IsQuotientCoveringMap q G)
    (aff : ∀ h : G, ∃ A : V →ᵃ[ℝ] V, ∀ v, A v = h • v)

def quotientProjection (g : G) : C(StartQuotient V g, B) :=
  ⟨Quotient.lift q (fun _ _ ⟨h, e⟩ ↦ e ▸ hp.map_smul h.val),
    continuous_quot_lift _ hp.continuous⟩

omit [AddCommGroup V] [Module ℝ V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] in
include hp in
private lemma centralCover (g : G) :
    IsQuotientCoveringMap (startClass (V := V) (g := g)) (Subgroup.centralizer { g }) where
  toIsQuotientMap := isQuotientMap_quotient_mk'
  continuous_const_smul h := continuous_const_smul h.val
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint v := by
    obtain ⟨U, hU, h⟩ := hp.disjoint v
    exact ⟨U, hU, fun c hc ↦ Subtype.ext (h c.val hc)⟩

omit [AddCommGroup V] [Module ℝ V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] in
private lemma start_at (g : G) (a : Twisted V g) :
    startOrbit hp g (forgetStart hp a) = startClass (a.val 0) := by
  change readStart g ((sectorHomeomorph hp g).symm (forgetStart hp a)) = _
  rw [← sector_mk hp g a, Homeomorph.symm_apply_apply]; rfl

omit [AddCommGroup V] [Module ℝ V]
    [ContinuousAdd V] [ContinuousSMul ℝ V] in
lemma start_projects (g : G) (a : Sector hp g) :
    quotientProjection hp g (startOrbit hp g a) = eval a.val := by
  obtain ⟨u, rfl⟩ := (open_start hp g).surjective a; rw [start_at]; rfl

abbrev straightMark (g : G) (v : V) :=
  straightLoop hp aff g (Quotient.mk _ v)

def deckCoordinates (v : V) : FundamentalGroup B (q v) ≃* G :=
  (hp.fundamentalGroupEquiv (⟨v, rfl⟩ : q ⁻¹' {q v})).trans (MulEquiv.inv' G).symm

private def downstairs (g : G) (v : V) :
    FundamentalGroup (StartQuotient V g) (startClass v) ≃* (Subgroup.centralizer { g }) :=
  ((centralCover hp g).fundamentalGroupEquiv
        (⟨v, rfl⟩ : (startClass (V := V) (g := g)) ⁻¹' {startClass v})).trans
    (MulEquiv.inv' _).symm

/-- **The fundamental group of an affine free-loop sector is the centralizer.**

Let $V\to B$ be a quotient covering for a group $G$ acting by continuous affine
transformations on a real topological vector space $V$. Fix $g\in G$ and $v\in V$. At the loop
projecting the straight segment from $v$ to $g\cdot v$, the fundamental group of the $[g]$
sector is isomorphic to $C_G(g)$. The sector uses the compact-open subspace topology. The
usual multiplication on the centralizer corresponds to the inverse of the endpoint
transformation of a lifted evaluation loop.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
def centralizerEquiv (g : G) (v : V) :
    FundamentalGroup (Sector hp g) (straightMark hp aff g v) ≃*
      (Subgroup.centralizer { g }) :=
  (FundamentalGroup.mulEquivOfHomotopyEquivAt (affineEquiv hp aff g)
        (straightMark hp aff g v) (startClass v) (start_straight hp aff g _)).trans
    (downstairs hp g v)

private lemma down_map (g : G) (v : V)
    (γ : FundamentalGroup (StartQuotient V g) (startClass v)) :
    deckCoordinates hp v (FundamentalGroup.map (quotientProjection hp g) (startClass v) γ) =
      (downstairs hp g v γ).val := by
  obtain ⟨c, h⟩ := Path.Homotopic.Quotient.mk_surjective γ.asHom
  obtain rfl : γ = .of (.mk c) := CategoryTheory.End.ext h.symm
  let e : startClass (g := g) ⁻¹' {startClass (g := g) v} := ⟨v, rfl⟩
  let z : q ⁻¹' {q v} := ⟨v, rfl⟩
  let C := centralCover hp g; let L := C.isCoveringMap.liftPath c.toContinuousMap v c.source
  let k := (C.fundamentalGroupToMulOpposite e (.of (.mk c))).unop
  have hk : k • v = L 1 :=
    C.unop_fundamentalGroupToMulOpposite_smul (e := e) (γ := .of (.mk c))
  have hx : q ∘ L = c.map (quotientProjection hp g).continuous :=
    funext fun t ↦
      congrArg (quotientProjection hp g) (congrFun (C.isCoveringMap.liftPath_lifts ..) t)
  have he :=
    hp.fundamentalGroupToMulOpposite_apply_mk_eq (e := z) (g := k.val) hx
      (C.isCoveringMap.liftPath_zero ..) hk.symm
  change
    (hp.fundamentalGroupToMulOpposite z
            (.of (.mk (c.map (quotientProjection hp g).continuous)))).unop⁻¹ =
      k.val⁻¹
  rw [he]; rfl

def sectorEval (g : G) : C(Sector hp g, B) :=
  eval.comp (ContinuousMap.subtypeVal {a : Loop B | label hp a = ConjClasses.mk g})

lemma eval_mark (g : G) (v : V) : sectorEval hp g (straightMark hp aff g v) = q v :=
  (start_projects hp g _).symm.trans
    (congrArg (quotientProjection hp g) (start_straight hp aff g (startClass v)))

/-- **Free-loop evaluation for an affine covering action induces the centralizer inclusion.**

Let $p:V\to B$ be a quotient covering for a continuous affine action of $G$ on a real
topological vector space $V$. In the sector $[g]$, take the loop projecting the segment from
$v$ to $g\cdot v$ as basepoint. Under the identifications of the sector fundamental group with
$C_G(g)$ and of $\pi_1(B,p(v))$ with $G$ using the chosen lift $v$, evaluation at zero induces
the inclusion $C_G(g)\hookrightarrow G$. Both identifications use inverse endpoints so their
group multiplication conventions agree.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
theorem evaluation_inclusion (g : G) (v : V)
    (γ : FundamentalGroup (Sector hp g) (straightMark hp aff g v)) :
    deckCoordinates hp v
        (FundamentalGroup.mapOfEq (sectorEval hp g) (eval_mark hp aff g v) γ) =
      (centralizerEquiv hp aff g v γ).val := by
  have ff : sectorEval hp g = (quotientProjection hp g).comp (startOrbit hp g) :=
    ContinuousMap.ext fun z ↦ (start_projects hp g z).symm
  have eq :=
    FundamentalGroup.mapOfEq_comp (startOrbit hp g) (quotientProjection hp g)
      (start_straight hp aff g (startClass v)) rfl
      (show
        ((quotientProjection hp g).comp (startOrbit hp g)) (straightMark hp aff g v) = q v
        by rw [← ff]; exact eval_mark ..)
  have hcomp : FundamentalGroup.mapOfEq (sectorEval hp g) (eval_mark hp aff g v) = _ :=
    (FundamentalGroup.mapOfEq_congr (f := sectorEval hp g) (g :=
          (quotientProjection hp g).comp (startOrbit hp g)) ff _ _).trans
      eq
  rw [hcomp]
  let d :=
    FundamentalGroup.mapOfEq (startOrbit hp g) (start_straight hp aff g (startClass v)) γ
  change
    deckCoordinates hp v
        (FundamentalGroup.mapOfEq (quotientProjection hp g) (x := startClass v) rfl d) =
      _
  rw [FundamentalGroup.mapOfEq_rfl]; exact down_map hp g v d

end Centralizer


/-! ## The topological disjoint union -/

section All

private abbrev rep (c : ConjClasses G) : G :=
  Quotient.out c

private lemma rep_eq (c : ConjClasses G) : ConjClasses.mk (rep c) = c :=
  Quotient.out_eq _

private def erase (hp : IsQuotientCoveringMap p G)
    (z : Σ c : ConjClasses G, Sector hp (rep c)) : Loop B :=
  z.2.val

private lemma erase_open (hp : IsQuotientCoveringMap p G) : IsOpenMap (erase hp) := by
  apply isOpenMap_sigma.mpr; intro c
  exact (sector_clopen hp (rep c)).isOpen.isOpenMap_subtype_val

private def decompositionAux (hp : IsQuotientCoveringMap p G) :
    (Σ c : ConjClasses G, Sector hp (rep c)) ≃ₜ Loop B := by
  let e : (Σ c : ConjClasses G, Sector hp (rep c)) ≃ Loop B :=
    { toFun := erase hp, invFun := fun a ↦ ⟨label hp a, ⟨a, (rep_eq _).symm⟩⟩,
      right_inv := fun _ ↦ rfl,
      left_inv := by
        rintro ⟨c, ⟨a, ha⟩⟩; change Sigma.mk (label hp a) _ = Sigma.mk c _
        have h := ha.trans (rep_eq c); cases h; rfl }
  exact
    e.toHomeomorphOfContinuousOpen (continuous_sigma fun _ ↦ continuous_subtype_val)
      (erase_open hp)

end All

/-- **The free-loop space of a quotient covering splits into open-and-closed sectors.**

For a quotient covering $E\to B$ by a group $G$, choose one representative $g$ of each
conjugacy class. The topological disjoint union, over these representatives, of
$P_g(E)/C_G(g)$ is homeomorphic to the compact-open space of free loops of $B$. Here $P_g(E)$
consists of paths from some $e$ to $g\cdot e$, and $C_G(g)$ acts pointwise. A summand may be
empty; it is not assumed that every group element is reached by lifting a loop from a
particular point.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
the author’s online edition, §1.1, Exercise 6, p. 38 (the free-homotopy/conjugacy bijection is
posed as an exercise), and §1.3, Proposition 1.40, pp. 72–73 (covering actions), as
background. The sector description is derived here. -/
def decomposition (hp : IsQuotientCoveringMap p G) :
    let _ := hp.toContinuousConstSMul
    (Σ c : ConjClasses G, TwistedQuotient E (Quotient.out c)) ≃ₜ Loop B := by
  let _ := hp.toContinuousConstSMul
  refine Homeomorph.trans ?_ (decompositionAux hp)
  exact
    { toEquiv := Equiv.sigmaCongrRight (fun c ↦ (sectorHomeomorph hp (rep c)).toEquiv)
      continuous_toFun :=
        continuous_sigma fun c ↦
          continuous_sigmaMk.comp (sectorHomeomorph hp (rep c)).continuous
      continuous_invFun :=
        continuous_sigma fun c ↦
          continuous_sigmaMk.comp (sectorHomeomorph hp (rep c)).symm.continuous }

section Endpoints
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [ContinuousAdd V] [ContinuousSMul ℝ V]
variable [MulAction G V] [ContinuousConstSMul G V] {q : V → B}
variable (hp : IsQuotientCoveringMap q G)
    (aff : ∀ h : G, ∃ A : V →ᵃ[ℝ] V, ∀ v, A v = h • v)

lemma eval_injective (g : G) (v : V) :
    Injective (FundamentalGroup.mapOfEq (sectorEval hp g) (eval_mark hp aff g v)) := by
  intro a b he; apply (centralizerEquiv hp aff g v).injective; apply Subtype.ext
  exact
    (evaluation_inclusion hp aff g v a).symm.trans
      ((congrArg (deckCoordinates hp v) he).trans (evaluation_inclusion hp aff g v b))

lemma evaluation_range (g : G) (v : V) :
    ((deckCoordinates hp v).toMonoidHom.comp
          (FundamentalGroup.mapOfEq (sectorEval hp g) (eval_mark hp aff g v))).range =
      Subgroup.centralizer { g } := by
  ext h; constructor
  · rintro ⟨a, rfl⟩
    change
      deckCoordinates hp v
          (FundamentalGroup.mapOfEq (sectorEval hp g) (eval_mark hp aff g v) a) ∈
        Subgroup.centralizer { g }
    rw [evaluation_inclusion]; exact (centralizerEquiv hp aff g v a).property
  · intro hh; let h' : Subgroup.centralizer { g } := ⟨h, hh⟩
    obtain ⟨a, ha⟩ := (centralizerEquiv hp aff g v).surjective h'
    exact ⟨a, (evaluation_inclusion hp aff g v a).trans (congrArg Subtype.val ha)⟩

end Endpoints

lemma label_from_lift (hp : IsQuotientCoveringMap p G) (a : Loop B) (c : C(I, E))
    (h : ∀ t, p (c t) = a.val t) (g : G) (hg : c 1 = g • c 0) :
    label hp a = ConjClasses.mk g :=
  (label_lift hp ⟨(a, c 0), (h 0).symm⟩).trans
    (congrArg ConjClasses.mk ((element_of_lift hp a c h g).mpr hg))

lemma rebase_lift (hp : IsQuotientCoveringMap p G) (a : Loop B) (e : E) (he : a.val 0 = p e)
    (h : G) :
    element hp ⟨(a, h • e), he.trans (hp.map_smul h).symm⟩ =
      h * element hp ⟨(a, e), he⟩ * h⁻¹ :=
  tag_conj hp ⟨(a, e), he⟩ h

lemma same_projected_path (hp : IsQuotientCoveringMap p G) {g : G} (a b : Twisted E g) :
    forgetStart hp a = forgetStart hp b ↔
      ∃ h : Subgroup.centralizer { g }, ∀ t, a.val t = h.val • b.val t := by
  let _ := hp.toContinuousConstSMul; rw [same_proj]; constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, fun _ ↦ rfl⟩
  · rintro ⟨h, he⟩; exact ⟨h, Subtype.ext (ContinuousMap.ext fun t ↦ (he t).symm)⟩

lemma decompose_mk (hp : IsQuotientCoveringMap p G) (c : ConjClasses G)
    (a : Twisted E (Quotient.out c)) :
    let _ := hp.toContinuousConstSMul
    decomposition hp ⟨c, Quotient.mk _ a⟩ = (forgetStart hp a).val := by rfl

end LoopSector
