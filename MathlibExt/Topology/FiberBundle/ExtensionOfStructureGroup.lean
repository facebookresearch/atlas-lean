/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.LocalAtTarget

/-! # Extension of the structure group of a topological principal bundle

We write a right action by `op h • q`. Thus the balance relation is
$[qh,g]=[q,\varphi(h)g]$, whereas the new right action multiplies $g$ on the right.
-/

noncomputable section

open Topology TopologicalSpace MulOpposite

namespace Topology.PrincipalBundle

variable {H G : Type*} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
variable (φ : H →ₜ* G) (Q : Type*) [MulAction Hᵐᵒᵖ Q]

@[instance_reducible] private def diagonal : MulAction H (Q × G) where
  smul h z := (op h⁻¹ • z.1, φ h * z.2)
  one_smul := by
    rintro ⟨q, g⟩
    change (op (1 : H)⁻¹ • q, φ 1 * g) = (q, g)
    simp
  mul_smul := by
    rintro h k ⟨q, g⟩
    change (op (h * k)⁻¹ • q, φ (h * k) * g) = (op h⁻¹ • (op k⁻¹ • q), φ h * (φ k * g))
    simp [mul_smul, mul_assoc]

private abbrev orbit := @MulAction.orbitRel H (Q × G) _ (diagonal φ Q)

/-- **The contracted product for extension of a structure group.**

Given a right $H$-space $Q$ and a continuous group homomorphism $\varphi:H\to G$, form the
orbit space of $Q\times G$ by the relation $(qh,g)\sim(q,\varphi(h)g)$. Its topology is
the quotient topology, not a product topology chosen after finding local coordinates.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8 and the paragraph after Definition 4.9, printed p. 89. -/
public def Contracted := Quotient (orbit φ Q)

/-- **The quotient topology of the contracted product.**

The topology on the extended total space is induced as a quotient of the product of the
original total space and the new group.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, using the associated quotient of Definition 4.6, printed p. 86. -/
@[no_expose] public instance contractedTopology [TopologicalSpace Q] :
    TopologicalSpace (Contracted φ Q) := inferInstanceAs (TopologicalSpace (Quotient (orbit φ Q)))

variable {Q}

/-- **A representative in the extended total space.**

A point of the original right $H$-space and an element of the new group $G$ determine a
point of the contracted product by taking their simultaneous orbit.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for the associated-space construction. -/
public def classOf (q : Q) (g : G) : Contracted φ Q := Quotient.mk _ (q, g)

private lemma class_eq {q q' : Q} {g g' : G} : classOf φ q g = classOf φ q' g' ↔
    ∃ h : H, op h⁻¹ • q' = q ∧ φ h * g' = g := by
  refine Quotient.eq.trans ?_
  change (∃ h : H, (op h⁻¹ • q', φ h * g') = (q, g)) ↔ _
  simp only [Prod.mk.injEq]

/-- **Moving a structure-group element between representatives.**

In the contracted product, moving the first coordinate by $h$ on the right has the same
effect as multiplying the second coordinate by $\varphi(h)$ on the left. The formula does not
require either group to be commutative.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, using the relation of §4.4, Definition 4.6, printed p. 86. -/
public theorem classOf_balance (q : Q) (h : H) (g : G) :
    classOf φ (op h • q) g = classOf φ q (φ h * g) :=
  (class_eq φ).mpr ⟨h⁻¹, by simp, by simp⟩

/-- **Identifications on extending a principal fiber.**

The images $[q,1]$ and $[q',1]$ coincide exactly when an element in the kernel of the
structure homomorphism carries $q$ to $q'$. Thus injectivity is not built into the map from
the old total space. This orbit criterion even holds before choosing a bundle projection.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8 and the homomorphism case following Definition 4.9, printed p. 89. The kernel
criterion for the map of total spaces is derived here. -/
public theorem classOf_one_eq_iff (q q' : Q) : classOf φ q 1 = classOf φ q' 1 ↔
    ∃ h : H, φ h = 1 ∧ op h • q = q' := by
  constructor
  · intro hq
    obtain ⟨h, hq, hg⟩ := (class_eq φ).mp hq
    refine ⟨h, by simpa using hg, ?_⟩
    rw [← hq, ← mul_smul]
    simp
  · rintro ⟨h, hφ, rfl⟩
    rw [classOf_balance, hφ, one_mul]

private def shift (k : G) : Contracted φ Q → Contracted φ Q :=
  Quotient.lift (fun z : Q × G ↦ classOf φ z.1 (z.2 * k)) (by
    rintro a b ⟨h, hab⟩
    subst a
    exact (class_eq φ).mpr ⟨h, rfl, (mul_assoc ..).symm⟩)

/-- **The action of the new structure group.**

Right multiplication on the second factor of the product descends to a right group action on
the contracted product. It commutes with the left translations used to form the quotient.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for the extended principal action. -/
@[no_expose] public instance contractedRightAction : MulAction Gᵐᵒᵖ (Contracted φ Q) where
  smul k z := shift φ k.unop z
  one_smul := by
    rintro ⟨q, g⟩
    change classOf φ q (g * 1) = _
    rw [mul_one]
    rfl
  mul_smul := by
    rintro k l ⟨q, g⟩
    change classOf φ q (g * (l.unop * k.unop)) = classOf φ q ((g * l.unop) * k.unop)
    rw [mul_assoc]

/-- **Right translation on the extended total space.**

The action of the new group leaves the original point in a representative unchanged and
multiplies the second coordinate on the right: $[q,g]k=[q,gk]$.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89; the right action in the extended bundle is written explicitly. -/
public theorem classOf_smul (q : Q) (g k : G) : op k • classOf φ q g = classOf φ q (g * k) := by
  exact Eq.refl _

variable [TopologicalSpace Q] [IsTopologicalGroup G] [ContinuousSMul Hᵐᵒᵖ Q]

/-- **The map to the contracted product is an open quotient map.**

For a continuous right action and continuous structure homomorphism into a topological group,
the quotient map from the product onto the extended total space is open. No discreteness,
local compactness or properness hypothesis is needed.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for the quotient. Openness follows here from Mathlib’s open
quotient theorem for group actions. -/
public theorem isOpenQuotientMap_classOf :
    IsOpenQuotientMap (fun z : Q × G ↦ classOf φ z.1 z.2) := by
  let : MulAction H (Q × G) := diagonal φ Q
  have : ContinuousConstSMul H (Q × G) :=
    ⟨fun h ↦ (continuous_fst.const_smul (op h⁻¹)).prodMk (continuous_snd.const_mul (φ h))⟩
  exact MulAction.isOpenQuotientMap_quotientMk

/-- **Continuity of the extended principal action.**

Right translation on the contracted product is jointly continuous in the new group element
and the point. This follows by descent along an open quotient map.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for the topological principal action. Joint continuity in
the quotient model is verified here. -/
public instance contractedContinuousSMul : ContinuousSMul Gᵐᵒᵖ (Contracted φ Q) where
  continuous_smul := by
    rw [← (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_classOf (Q := Q) φ)).continuous_comp_iff]
    exact (isOpenQuotientMap_classOf (Q := Q) φ).continuous.comp
      (continuous_snd.fst.prodMk (continuous_snd.snd.mul (continuous_unop.comp continuous_fst)))

/-- **Equivariant product charts for a principal bundle.**

A projection is invariant under the right action and has, near each basepoint, a homeomorphism
from its restricted total space to the product of the open set and the group. The first chart
coordinate is the projection; the second takes the right action to right multiplication.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=101), §4.4,
Definition 4.3 and the proof of Proposition 4.4, printed p. 84. Here the right-equivariant
local charts are specified directly. -/
@[expose] public def HasPrincipalCharts (H : Type*) [Group H] [TopologicalSpace H] {E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B] [MulAction Hᵐᵒᵖ E] (p : C(E, B)) : Prop :=
  (∀ h : H, ∀ z, p (op h • z) = p z) ∧ ∀ b : B, ∃ U : Opens B, b ∈ U ∧
    ∃ e : (p ⁻¹' (U : Set B)) ≃ₜ U × H, (∀ z, ((e z).1 : B) = p z) ∧
      ∀ (h : H) (z z' : p ⁻¹' (U : Set B)), z'.val = op h • z.val → (e z').2 = (e z).2 * h

variable {B : Type*} [TopologicalSpace B] {p : C(Q, B)} (hp : HasPrincipalCharts H p)

/-- **Projection of the extended bundle onto its original base.**

A point represented by $(q,g)$ projects to the basepoint of $q$. The projection is continuous
for the quotient topology on the contracted product.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89; the associated projection is defined in §4.4, printed p. 87. -/
public def projection : C(Contracted φ Q, B) where
  toFun := Quotient.lift (fun z : Q × G ↦ p z.1) (by rintro a b ⟨h, rfl⟩; exact hp.1 h⁻¹ b.1)
  continuous_toFun := (isOpenQuotientMap_classOf φ).continuous_comp_iff.mp
    (p.continuous.comp continuous_fst)

/-- **The extended projection on a representative.**

The projection forgets the new group coordinate: $[q,g]$ lies over $p(q)$ for all $g$.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89. -/
@[simp] public theorem projection_classOf (q : Q) (g : G) :
    projection φ hp (classOf φ q g) = p q := by
  exact Eq.refl _

private lemma invariant (k : G) (z : Contracted φ Q) :
    projection φ hp (op k • z) = projection φ hp z := by
  obtain ⟨q, g⟩ := z
  rfl

section Chart

variable (U : Opens B) (e : (p ⁻¹' (U : Set B)) ≃ₜ U × H)
variable (base : ∀ z : p ⁻¹' (U : Set B), ((e z).1 : B) = p z)
variable (eqv : ∀ (h : H) (z z' : p ⁻¹' (U : Set B)), z'.val = op h • z.val →
  (e z').2 = (e z).2 * h)

private abbrev sec (u : U) := e.symm (u, 1)

include base in
omit [MulAction Hᵐᵒᵖ Q] [ContinuousSMul Hᵐᵒᵖ Q] in
private lemma sec_base (u : U) : p (sec U e u).val = u.val :=
  (base _).symm.trans (congrArg (fun z : U × H ↦ z.1.val) (e.apply_symm_apply _))

include hp base eqv in
omit [ContinuousSMul Hᵐᵒᵖ Q] in
private lemma bySection (z : p ⁻¹' (U : Set B)) : op (e z).2 • (sec U e (e z).1).val = z.val := by
  let a := (e z).2
  let s := sec U e (e z).1
  let t : p ⁻¹' (U : Set B) := ⟨op a • s.val, by simpa only [Set.mem_preimage, hp.1] using s.2⟩
  have ht : e t = e z := by
    apply Prod.ext
    · apply Subtype.ext
      exact (base t).trans ((hp.1 a s.val).trans (sec_base U e base (e z).1))
    · have h := eqv a s t rfl
      simpa [s, sec, a] using h
  exact congrArg Subtype.val (e.injective ht)

private abbrev extU := (projection φ hp) ⁻¹' (U : Set B)

private def fromChart (u : U × G) : extU φ hp U :=
  ⟨classOf φ (sec U e u.1).val u.2, (sec U e u.1).property⟩

private lemma fromChart_cont : Continuous (fromChart φ hp U e) := by
  apply Continuous.subtype_mk
  exact (isOpenQuotientMap_classOf (Q := Q) φ).continuous.comp
    ((continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk continuous_const))).prodMk continuous_snd)

include base eqv in
private lemma fromChart_inj : Function.Injective (fromChart φ hp U e) := by
  rintro ⟨u, g⟩ ⟨v, k⟩ h
  have he : classOf φ (sec U e u).val g = classOf φ (sec U e v).val k := congrArg Subtype.val h
  obtain ⟨a, hs, hk⟩ := (class_eq φ).mp he
  have huv : v = u := by
    apply Subtype.ext
    exact (sec_base U e base v).symm.trans
      ((hp.1 a⁻¹ _).symm.trans ((congrArg p hs).trans (sec_base U e base u)))
  subst v
  have ha := eqv a⁻¹ (sec U e u) (sec U e u) hs.symm
  have ha1 : a = 1 := by simpa [sec] using ha.symm
  subst a
  simpa using hk.symm

private def localRep := (extU φ hp U).restrictPreimage (fun z : Q × G ↦ classOf φ z.1 z.2)

private def toCoordinates (z : (fun v : Q × G ↦ classOf φ v.1 v.2) ⁻¹' extU φ hp U) : U × G :=
  let w : p ⁻¹' (U : Set B) := ⟨z.val.1, z.2⟩
  ((e w).1, φ (e w).2 * z.val.2)

private lemma coordinates_cont : Continuous (toCoordinates φ hp U e) := by
  let j : ((fun v : Q × G ↦ classOf φ v.1 v.2) ⁻¹' extU φ hp U) → (p ⁻¹' (U : Set B)) :=
    fun z ↦ ⟨z.val.1, z.2⟩
  have h : Continuous (fun z ↦ e (j z)) :=
    e.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  exact h.fst.prodMk ((φ.continuous.comp h.snd).mul (continuous_snd.comp continuous_subtype_val))

include base eqv in
private lemma from_to (z : (fun v : Q × G ↦ classOf φ v.1 v.2) ⁻¹' extU φ hp U) :
    fromChart φ hp U e (toCoordinates φ hp U e z) = localRep φ hp U z := by
  let w : p ⁻¹' (U : Set B) := ⟨z.val.1, z.2⟩
  apply Subtype.ext
  change classOf φ (sec U e (e w).1).val (φ (e w).2 * z.val.2) = classOf φ w.val z.val.2
  rw [← classOf_balance, bySection hp U e base eqv w]

include base eqv in
/-- **Local coordinates on a bundle with extended structure group.**

In a principal chart write $q$ over $u$ with old group coordinate $a$. The extended chart
sends $[q,g]$ to $(u,\varphi(a)g)$, not $(u,g\varphi(a))$. This is a homeomorphism for the
quotient topology even when the homomorphism has nontrivial kernel.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89; the normalized formula on representatives is derived here. -/
public theorem exists_extensionChart : ∃ c : ((projection φ hp) ⁻¹' (U : Set B)) ≃ₜ U × G,
    ∀ (q : p ⁻¹' (U : Set B)) (g : G),
      c ⟨classOf φ q.val g, by
        change projection φ hp (classOf φ q.val g) ∈ U
        rw [projection_classOf]
        exact q.property⟩ = ((e q).1, φ (e q).2 * g) := by
  let r := localRep φ hp U
  have hr : IsOpenQuotientMap r := (isOpenQuotientMap_classOf φ).restrictPreimage _
  let f := fromChart φ hp U e
  have hf : Function.Bijective f := ⟨fromChart_inj φ hp U e base eqv, fun z ↦ by
    obtain ⟨w, rfl⟩ := hr.surjective z
    exact ⟨_, from_to φ hp U e base eqv w⟩⟩
  let d := Equiv.ofBijective f hf
  let c : extU φ hp U ≃ₜ U × G :=
    { toEquiv := d.symm
      continuous_toFun := hr.continuous_comp_iff.mp (by
        have h : d.symm ∘ r = toCoordinates φ hp U e := funext fun z ↦
          d.symm_apply_eq.mpr (from_to φ hp U e base eqv z).symm
        exact h.symm ▸ coordinates_cont φ hp U e)
      continuous_invFun := fromChart_cont φ hp U e }
  refine ⟨c, fun q g ↦ ?_⟩
  let z : (fun v : Q × G ↦ classOf φ v.1 v.2) ⁻¹' extU φ hp U := ⟨(q.val, g), q.property⟩
  change c (localRep φ hp U z) = toCoordinates φ hp U e z
  rw [← from_to φ hp U e base eqv z]
  exact c.apply_symm_apply _

end Chart

/-- **Extension of the structure group of a principal bundle.**

A principal right $H$-bundle and a continuous homomorphism $H\to G$ of topological groups
give a principal right $G$-bundle over the same base. The total space is the contracted
product, the right action is continuous, and the local product charts intertwine it with
right multiplication on $G$. No normality, injectivity or surjectivity is required.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for a subgroup, and the paragraph following Definition 4.9
on the same page for a homomorphism. -/
public theorem hasPrincipalCharts_projection : HasPrincipalCharts G (projection φ hp) := by
  refine ⟨invariant φ hp, fun b ↦ ?_⟩
  obtain ⟨U, hU, e, base, eqv⟩ := hp.2 b
  obtain ⟨c, hc⟩ := exists_extensionChart φ hp U e base eqv
  refine ⟨U, hU, c, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    obtain ⟨q, g⟩ := z
    exact (congrArg (fun w : U × G ↦ w.1.val) (hc ⟨q, hz⟩ g)).trans (base _)
  · rintro k ⟨z, hz⟩ ⟨z', hz'⟩ h
    change z' = op k • z at h
    subst z'
    obtain ⟨q, g⟩ := z
    have h₀ := congrArg Prod.snd (hc ⟨q, hz⟩ g)
    have h₁ := congrArg Prod.snd (hc ⟨q, hz⟩ (g * k))
    exact h₁.trans ((mul_assoc ..).symm.trans (congrArg (· * k) h₀.symm))

/-- **The universal equivariant map from the extended space.**

A continuous map from the original right $H$-space to a right $G$-space, equivariant along
$\varphi$, extends uniquely to a continuous $G$-equivariant map on the contracted product
whose value at $[q,1]$ is the original value at $q$. This property needs no bundle projection.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=106), §4.5,
Proposition 4.8, printed p. 89, for the associated-space construction. The equivariant
universal property is derived here. -/
public theorem existsUnique_equivariantExtension {T : Type*} [TopologicalSpace T]
    [MulAction Gᵐᵒᵖ T] [ContinuousSMul Gᵐᵒᵖ T] (f : C(Q, T))
    (hf : ∀ (q : Q) (h : H), f (op h • q) = op (φ h) • f q) :
    ∃! F : C(Contracted φ Q, T), (∀ q, F (classOf φ q 1) = f q) ∧
      ∀ (k : G) z, F (op k • z) = op k • F z := by
  let d (z : Q × G) : T := op z.2 • f z.1
  have hc : Continuous d :=
    (continuous_op.comp continuous_snd).smul (f.continuous.comp continuous_fst)
  let lift := Quotient.lift d (s := orbit φ Q) (by
    rintro a b ⟨h, rfl⟩
    change op (φ h * b.2) • f (op h⁻¹ • b.1) = op b.2 • f b.1
    rw [hf, map_inv, op_mul, mul_smul]
    simp)
  let F : C(Contracted φ Q, T) := ⟨lift, (isOpenQuotientMap_classOf φ).continuous_comp_iff.mp hc⟩
  refine ⟨F, ⟨fun q ↦ ?_, fun k z ↦ ?_⟩, fun E he ↦ ?_⟩
  · change op (1 : G) • f q = _
    simp
  · obtain ⟨q, g⟩ := z
    change op (g * k) • f q = op k • (op g • f q)
    rw [op_mul, mul_smul]
  · ext z
    obtain ⟨q, g⟩ := z
    change E (classOf φ q g) = op g • f q
    have h := he.2 g (classOf φ q 1)
    rw [classOf_smul, one_mul, he.1] at h
    exact h

end Topology.PrincipalBundle
