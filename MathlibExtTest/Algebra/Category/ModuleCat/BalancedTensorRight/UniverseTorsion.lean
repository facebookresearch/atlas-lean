/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.BalancedTensorRight.UniverseLongExact
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.PresentationBoundarySign
public import Mathlib.Algebra.Module.Equiv.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum

/-!
# Torsion and boundaries with independent Tor carrier universes

The cokernel sequence of multiplication by 4 has a projective presentation
computing degree one with coefficient ZMod 4. This coefficient need not
be projective or flat. The presentation boundary theorem determines the
negative sign, and the examples use the scalar action, coefficient and
height maps.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits MulOpposite
open scoped TensorProduct

namespace IndependentCarrierTorTorsion

/-- **The native integer action through the opposite ring.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. The original working carrier height is \(H=1\).

\[
\operatorname{unop} : \mathbb Z^{\mathrm{op}} \longrightarrow \mathbb Z \quad \text{is a ring
homomorphism}.
\]

The coefficient right action is obtained from this actual opposite-ring map.

Source: derived here. -/
def integerUnop : ℤᵐᵒᵖ →+* ℤ :=
  (RingHom.id ℤ).fromOpposite (fun x y => show Commute x y from mul_comm x y)

local instance coefficientRightInteger : Module ℤᵐᵒᵖ (ZMod 4) :=
  Module.compHom (ZMod 4) integerUnop
local instance coefficientActions : SMulCommClass ℤ ℤᵐᵒᵖ (ZMod 4) := by
  refine ⟨?_⟩
  intro r s x
  change r • (s.unop • x) = s.unop • (r • x)
  exact smul_comm r s.unop x

abbrev C := ModuleCat.{0} ℤᵐᵒᵖ
abbrev D := ModuleCat.{1} ℤᵐᵒᵖ
abbrev Z : C := ModuleCat.of ℤᵐᵒᵖ ℤᵐᵒᵖ
abbrev U := ModuleCat.uliftFunctor.{1, 0} ℤᵐᵒᵖ
abbrev F := ModuleCat.BalancedTensorRight.largeTensorFunctorAt.{1, 0, 0, 0, 0}
  ℤ ℤ (ZMod 4)

/-- **Multiplication by four on the regular integer module.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. The original working carrier height is \(H=1\).

\[
4_Z:Z\longrightarrow Z,\qquad x\longmapsto4x.
\]

This is the actual source morphism of the cokernel short complex.

Source: derived here. -/
def fourMap : Z ⟶ Z :=
  ModuleCat.ofHom (LinearMap.mulLeft ℤᵐᵒᵖ (op (4 : ℤ)))

local instance fourMap_mono : Mono fourMap := by
  apply (ModuleCat.mono_iff_injective fourMap).mpr
  intro x y h
  change (op (4 : ℤ)) * x = (op (4 : ℤ)) * y at h
  exact mul_left_cancel₀ (by decide : (op (4 : ℤ)) ≠ 0) h

abbrev Q : ShortComplex C := ShortComplex.cokernelSequence fourMap

/-- **The original multiplication-by-four sequence is short exact.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). The original working carrier height is \(H=1\).

\[
0\longrightarrow Z\xrightarrow{4_Z}Z\longrightarrow\operatorname{coker}(4_Z)\longrightarrow0.
\]

Injectivity of the actual multiplication map and its native cokernel prove short exactness.

Source: derived here. -/
theorem shortExact : Q.ShortExact := by
  apply ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact fourMap)
  · change Mono fourMap
    infer_instance
  · change Epi (cokernel.π fourMap)
    infer_instance

abbrev QU := Q.map U

/-- **The native source lift preserves the short exact sequence.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). The original working carrier height is \(H=1\).

\[
0\longrightarrow UZ\xrightarrow{U(4_Z)}UZ\longrightarrow U\operatorname{coker}(4_Z)\longrightarrow0.
\]

The lift uses the original source sequence and its existing exactness proof.

Source: derived here. -/
theorem liftedShortExact : QU.ShortExact := shortExact.map_of_exact U

local instance presentationSourceOneProjective : Projective QU.X₁ := by
  change Projective (ModuleCat.of ℤᵐᵒᵖ (ULift.{1} ℤᵐᵒᵖ))
  infer_instance

local instance presentationSourceZeroProjective : Projective QU.X₂ := by
  change Projective (ModuleCat.of ℤᵐᵒᵖ (ULift.{1} ℤᵐᵒᵖ))
  infer_instance

/-- **A projective resolution from the lifted source presentation.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). The original working carrier height is \(H=1\).

The two presentation modules of \(Q^U\) carry their native projective structures.

\[
P\in\operatorname{ProjectiveResolution}(Q_3^U).
\]

The resolution is constructed from the actual lifted presentation, independently of the
torsion coefficient.

Source: derived here. -/
def P : ProjectiveResolution QU.X₃ :=
  ProjectiveResolution.ofPresentation QU liftedShortExact

abbrev K := (F.mapHomologicalComplex (ComplexShape.down ℕ)).obj
  (ProjectiveResolution.presentationComplex QU)
abbrev T : D := F.obj QU.X₁

/-- **The actual tensor of multiplication by four is zero.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
F(Q^U.f)=0:T\longrightarrow F(Q_2^U).
\]

The coefficient ring satisfies 4B=0, so this original tensor morphism vanishes.

Source: derived here. -/
theorem tensor_four_zero : F.map QU.f = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.toAddMonoidHom_injective
  apply TensorProduct.Balanced.addHom_ext ℤ ℤ (ULift.{1} ℤᵐᵒᵖ) (ULift.{1} (ZMod 4))
  intro x y
  change (ModuleCat.BalancedTensorRight.tensorMap ℤ ℤ (ULift.{1} (ZMod 4))
      (U.map fourMap)).hom
      (TensorProduct.Balanced.mk ℤ ℤ (ULift.{1} ℤᵐᵒᵖ) (ULift.{1} (ZMod 4)) x y) = 0
  have hMap := ModuleCat.BalancedTensorRight.tensorMap_mk ℤ ℤ (ULift.{1} (ZMod 4))
    (A := U.obj Z) (A' := U.obj Z) (U.map fourMap) x y
  refine hMap.trans ?_
  change TensorProduct.Balanced.mk ℤ ℤ (ULift.{1} ℤᵐᵒᵖ) (ULift.{1} (ZMod 4))
    ((op (4 : ℤ)) • x) y = 0
  rw [TensorProduct.Balanced.balance]
  have hy : (4 : ℤ) • y = 0 := by
    apply ULift.ext
    change (4 : ℤ) • y.down = 0
    rw [← Int.cast_smul_eq_zsmul (R := ZMod 4)]
    change (4 : ZMod 4) * y.down = 0
    rw [show (4 : ZMod 4) = 0 by decide, zero_mul]
  rw [hy, map_zero]

/-- **The presentation identity defines a degree-one cycle.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(K\) be the tensor of the native presentation complex of \(Q^U\).

\[
d^K_{1,0}\circ1_T=0,\qquad d^K_{1,0}:K_1\longrightarrow K_0.
\]

The actual differential vanishes because it tensors multiplication by four.

Source: derived here. -/
theorem cycle_condition : (𝟙 T) ≫ K.d 1 0 = 0 := by
  change (𝟙 T) ≫ F.map ((ProjectiveResolution.presentationComplex QU).d 1 0) = 0
  have hd := ProjectiveResolution.presentationComplex_d_zero QU
  have h := congrArg (fun f : QU.X₁ ⟶ QU.X₂ => (𝟙 T) ≫ F.map f) hd
  exact h.trans ((Category.id_comp _).trans tensor_four_zero)

/-- **The actual presentation cycle gives a Tor class.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(K\) be the tensor of the native projective presentation.

\[
c:T\longrightarrow\operatorname{Tor}_1^{H}(Q_3,B).
\]

The map is the native cycle inclusion followed by the native homology quotient and
presentation comparison.

Source: derived here. -/
def classMap : T ⟶
    ModuleCat.BalancedTensorRight.torObjAt.{1, 0, 0, 0, 0} ℤ ℤ (ZMod 4) 1 Q.X₃ :=
  K.liftCycles (i := 1) (𝟙 T) 0 (by simp) cycle_condition ≫ K.homologyπ 1 ≫
    (P.isoLeftDerivedObj F 1).inv

/-- **The actual presentation boundary has the negative sign.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. Let \(c:T\to\operatorname{Tor}_1^{H}(Q_3,B)\) be the class map supplied
by the native projective presentation, and let \(p:T\to B\) be the integer-coordinate probe.
The original working carrier height is \(H=1\).

Let \(\partial:\operatorname{Tor}_1^H(Q_3,B)\to T\) be the native boundary into tensor.

\[
\partial\circ c=-1_T:T\longrightarrow T.
\]

The sign is the one computed by the actual original projective presentation.

Source: derived here. -/
theorem boundary_sign :
    classMap ≫ ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) Q shortExact = -(𝟙 T) := by
  exact ProjectiveResolution.presentationBoundary_cycle_sign QU liftedShortExact F
    (𝟙 T) ((Category.id_comp _).trans tensor_four_zero)

/-- **The original integer coordinate of a lifted source element.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
\lambda : \operatorname{ULift}(\mathbb Z^{\mathrm{op}}) \longrightarrow  B ,  \qquad  \lambda(x)
= \overline{x.\operatorname{down}.\operatorname{unop}}.
\]

This is integer-linear under the native opposite-ring action.

Source: derived here. -/
def inputCoordinate : ULift.{1} ℤᵐᵒᵖ →ₗ[ℤ] ZMod 4 :=
  (Int.castRingHom (ZMod 4)).toAddMonoidHom.toIntLinearMap.comp
    ((MulOpposite.opLinearEquiv ℤ : ℤ ≃ₗ[ℤ] ℤᵐᵒᵖ).symm.toLinearMap.comp
      (ULift.moduleEquiv : ULift.{1} ℤᵐᵒᵖ ≃ₗ[ℤ] ℤᵐᵒᵖ).toLinearMap)

/-- **An integer-linear probe on the original balanced quotient.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
p : T \longrightarrow  B ,  \qquad  p([x , y]) =
\overline{x.\operatorname{down}.\operatorname{unop}}\, y.\operatorname{down}.
\]

The literal multiplication formula descends through the actual balanced tensor relations.

Source: derived here. -/
def probe : T →ₗ[ℤ] ZMod 4 :=
  TensorProduct.Balanced.lift
    (((LinearMap.mul ℤ (ZMod 4)).compl₂
      (ULift.moduleEquiv : ULift.{1} (ZMod 4) ≃ₗ[ℤ] ZMod 4).toLinearMap).comp
      inputCoordinate)
    (fun r x y => by
      change ((x.down.unop * r : ℤ) : ZMod 4) * y.down =
        (x.down.unop : ZMod 4) * (r • y.down)
      rw [Int.cast_mul, ← Int.cast_smul_eq_zsmul (R := ZMod 4)]
      change ((x.down.unop : ZMod 4) * (r : ZMod 4)) * y.down =
        (x.down.unop : ZMod 4) * ((r : ZMod 4) * y.down)
      exact mul_assoc _ _ _)

abbrev word : T :=
  TensorProduct.Balanced.mk ℤ ℤ (ULift.{1} ℤᵐᵒᵖ) (ULift.{1} (ZMod 4))
    (ULift.up (op (1 : ℤ))) (ULift.up (1 : ZMod 4))

/-- **The probe retains both original coordinates.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

For lifted source and coefficient elements \(x,y\), evaluate the actual balanced quotient
generator.

\[
p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\in\mathbb Z/4.
\]

Neither coordinate is replaced by a chosen comparison value.

Source: derived here. -/
theorem probe_mk (x : ULift.{1} ℤᵐᵒᵖ) (y : ULift.{1} (ZMod 4)) :
    probe (TensorProduct.Balanced.mk ℤ ℤ (ULift.{1} ℤᵐᵒᵖ)
      (ULift.{1} (ZMod 4)) x y) = (x.down.unop : ZMod 4) * y.down := rfl

/-- **The original balanced unit word has probe value one.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
p(w)=1\in\mathbb Z/4.
\]

The word uses the native lifted integer one and coefficient one.

Source: derived here. -/
theorem probe_word : probe word = 1 := by
  rfl

/-- **The signed boundary detects residue three.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. Let \(c:T\to\operatorname{Tor}_1^{H}(Q_3,B)\) be the class map supplied
by the native projective presentation, and let \(p:T\to B\) be the integer-coordinate probe.
The original working carrier height is \(H=1\).

Let \(\partial:\operatorname{Tor}_1^H(Q_3,B)\to T\) be the native boundary.

\[
p(\partial(c(w)))=3=-1\in\mathbb Z/4.
\]

The actual balanced unit and the original negative boundary produce this residue.

Source: derived here. -/
theorem boundary_value_three :
    probe ((ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) Q shortExact).hom (classMap.hom word)) = 3 := by
  have h := ConcreteCategory.congr_hom boundary_sign word
  have h' := congrArg probe h
  change probe ((ModuleCat.BalancedTensorRight.torBoundaryToTensorAt
    ℤ ℤ (ZMod 4) Q shortExact).hom (classMap.hom word)) = probe (-word) at h'
  exact h'.trans ((probe.map_neg word).trans
    ((congrArg (fun x : ZMod 4 => -x) probe_word).trans (by decide : -(1 : ZMod 4) = 3)))

/-- **The constructed degree-one Tor class is nonzero.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. Let \(c:T\to\operatorname{Tor}_1^{H}(Q_3,B)\) be the class map supplied
by the native projective presentation, and let \(p:T\to B\) be the integer-coordinate probe.
The original working carrier height is \(H=1\).

\[
c(w)\ne0\quad\text{in }\operatorname{Tor}_1^H(Q_3,B).
\]

Its native boundary has probe value three, which is nonzero modulo four.

Source: derived here. -/
theorem actual_Tor_class_nonzero : classMap.hom word ≠ 0 := by
  intro h
  let d := ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
    ℤ ℤ (ZMod 4) Q shortExact
  have hv : probe (d.hom (classMap.hom word)) = 3 := boundary_value_three
  have hz := congrArg (fun x => probe (d.hom x)) h
  have hz' : probe (d.hom (classMap.hom word)) = 0 :=
    hz.trans ((congrArg probe (map_zero d.hom)).trans (map_zero probe))
  exact (by decide : (0 : ZMod 4) ≠ 3) (hz'.symm.trans hv)

/-- **The actual coefficient multiplication by three.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
t:B\longrightarrow B,\qquad t(x)=3x\quad\text{is integer-linear}.
\]

It is a genuine coefficient morphism in the original torsion module.

Source: derived here. -/
def tripleCoefficient : ZMod 4 →ₗ[ℤ] ZMod 4 := (3 : ℕ) • LinearMap.id

/-- **Tripling respects the original right integer action.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(t:B\to B\) be \(t(x)=3x\). Let \(s\in\mathbb Z^{\mathrm{op}}\) and \(x\in B\).

\[
t(x\cdot s)=t(x)\cdot s.
\]

This supplies the required right-action compatibility of the integer-linear coefficient map.

Source: derived here. -/
theorem tripleCoefficient_outer (s : ℤᵐᵒᵖ) (x : ZMod 4) :
    tripleCoefficient (s • x) = s • tripleCoefficient x := by
  change tripleCoefficient (integerUnop s • x) = integerUnop s • tripleCoefficient x
  exact tripleCoefficient.toAddMonoidHom.map_zsmul (integerUnop s) x

/-- **Tripling has underived probe value three.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(\tau_0:T\to T\) be the actual lifted tensor coefficient transformation induced by
\(t\).


Here \(t:B\to B\) is the actual integer-linear coefficient map \(t(x)=3x\); \(\tau_0\) is
its underived coefficient transformation.
\[
p(\tau_0(w))=3\in\mathbb Z/4.
\]

The original balanced word is retained under the nonidentity coefficient map.

Source: derived here. -/
theorem triple_tensor_value :
    probe (((ModuleCat.BalancedTensorRight.tensorCoefficientTransformationAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer).app Q.X₁).hom word) = 3 := by
  have h := ModuleCat.BalancedTensorRight.tensorCoefficientTransformationAt_mk.{1, 0, 0, 0, 0}
    ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer Q.X₁ (op 1) 1
  have h' := congrArg probe h
  have hProbe : probe (TensorProduct.Balanced.mk ℤ ℤ (ULift.{1} ℤᵐᵒᵖ)
      (ULift.{1} (ZMod 4)) (ULift.up (op 1)) (ULift.up (tripleCoefficient 1))) = 3 := by
    rw [probe_mk]
    norm_num [tripleCoefficient]
  exact h'.trans hProbe

/-- **Tripling the genuine Tor class gives signed probe value one.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. Let \(c:T\to\operatorname{Tor}_1^{H}(Q_3,B)\) be the class map supplied
by the native projective presentation, and let \(p:T\to B\) be the integer-coordinate probe.
The original working carrier height is \(H=1\).

Let \(\tau_1\) be the actual degree-one coefficient transformation induced by \(t(x)=3x\),
and \(\partial\) the native boundary.

\[
p(\partial(\tau_1(c(w))))=1=-3\in\mathbb Z/4.
\]

This follows the actual coefficient map and retains the original boundary sign.

Source: derived here. -/
theorem triple_Tor_boundary_value :
    probe ((ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) Q shortExact).hom
      (((ModuleCat.BalancedTensorRight.torCoefficientTransformationAt.{1, 0, 0, 0, 0}
        ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 1).app Q.X₃).hom
        (classMap.hom word))) = 1 := by
  let α := ModuleCat.BalancedTensorRight.torCoefficientTransformationAt.{1, 0, 0, 0, 0}
    ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 1
  let β := (ModuleCat.BalancedTensorRight.tensorCoefficientTransformationAt.{1, 0, 0, 0, 0}
    ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer).app Q.X₁
  let d := ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
    ℤ ℤ (ZMod 4) Q shortExact
  have hNat : α.app Q.X₃ ≫ d = d ≫ β :=
    ModuleCat.BalancedTensorRight.torBoundaryToTensorAt_natural_coefficient
      ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer Q shortExact
  have hWord := ConcreteCategory.congr_hom boundary_sign word
  have h := ConcreteCategory.congr_hom hNat (classMap.hom word)
  have h' := congrArg probe h
  change probe (d.hom ((α.app Q.X₃).hom (classMap.hom word))) =
    probe (β.hom (d.hom (classMap.hom word))) at h'
  have hWord' : d.hom (classMap.hom word) = -word := hWord
  have hValue : probe (β.hom (d.hom (classMap.hom word))) = -probe (β.hom word) :=
    (congrArg (fun x => probe (β.hom x)) hWord').trans
      ((congrArg probe (map_neg β.hom word)).trans (map_neg probe (β.hom word)))
  exact h'.trans (hValue.trans ((congrArg (fun x : ZMod 4 => -x) triple_tensor_value).trans
    (by decide : -(3 : ZMod 4) = 1)))

/-- **Multiplication by two on the original short complex.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

\[
2_Q:Q\longrightarrow Q,\qquad (2_Q)_i=2\,1_{Q_i}.
\]

The native additive-category scalar action gives the actual short-complex morphism.

Source: derived here. -/
def twiceSequence : Q ⟶ Q := (2 : ℕ) • (𝟙 Q)

/-- **The original sequence and coefficient maps commute.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(L_0(Q)\) be the actual degree-zero Tor window, \(s=L_0(2_Q)\), and \(t_L\) its
coefficient map induced by tripling.

\[
t_L\circ s=s\circ t_L:L_0(Q)\longrightarrow L_0(Q).
\]

Both maps are the actual nonidentity maps of the same original window.

Source: derived here. -/
theorem actual_window_interchange :
    ModuleCat.BalancedTensorRight.torLongSequenceMapAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) 0 Q Q twiceSequence shortExact shortExact ≫
      ModuleCat.BalancedTensorRight.torLongSequenceCoefficientMapAt.{1, 0, 0, 0, 0}
        ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q shortExact =
    ModuleCat.BalancedTensorRight.torLongSequenceCoefficientMapAt.{1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q shortExact ≫
      ModuleCat.BalancedTensorRight.torLongSequenceMapAt.{1, 0, 0, 0, 0}
        ℤ ℤ (ZMod 4) 0 Q Q twiceSequence shortExact shortExact :=
  ModuleCat.BalancedTensorRight.torLongSequenceMapAt_coefficient_interchange
    ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q Q twiceSequence
      shortExact shortExact

/-- **Tripling commutes with the actual window height comparison.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. The original working carrier height is \(H=1\). Let \(p:T\to B\) be the
balanced quotient probe
\(p([x,y])=\overline{x.\operatorname{down}.\operatorname{unop}}\,y.\operatorname{down}\).

Let \(L_0^1(Q),L_0^2(Q)\) be the working windows at heights one and two, let
\(\tau_L^1,\tau_L^2\) be their tripling maps, and let \(e_L:U_2L_0^1(Q)\cong L_0^2(Q)\) be
the native height chart.


Here \(U_2:D\to\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{2}\) is the native carrier lift from
height one to height two.
\[
e_L\circ U_2(\tau_L^1)=\tau_L^2\circ e_L.
\]

The fixed original torsion coefficient and original short sequence remain the inputs at both
heights.

Source: derived here. -/
theorem actual_window_height_coefficient :
    Functor.whiskerRight
        (ModuleCat.BalancedTensorRight.torLongSequenceCoefficientMapAt.{1, 0, 0, 0, 0}
          ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q shortExact)
        (ModuleCat.uliftFunctor.{2, 1} ℤᵐᵒᵖ) ≫
      (ModuleCat.BalancedTensorRight.torLongSequenceHeightIsoAt.{2, 1, 0, 0, 0, 0}
        ℤ ℤ (ZMod 4) 0 Q shortExact).hom =
    (ModuleCat.BalancedTensorRight.torLongSequenceHeightIsoAt.{2, 1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) 0 Q shortExact).hom ≫
      ModuleCat.BalancedTensorRight.torLongSequenceCoefficientMapAt.{2, 0, 0, 0, 0}
        ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q shortExact :=
  ModuleCat.BalancedTensorRight.torLongSequenceHeightIsoAt_natural_coefficient
    ℤ ℤ (ZMod 4) (ZMod 4) tripleCoefficient tripleCoefficient_outer 0 Q shortExact

/-- **The same actual class retains the boundary law at a larger height.**

Let \(B=\mathbb Z/4\), with its native commuting left and right integer actions. Let
\(C=\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{0}\), \(D=\mathsf{Mod}_{\mathbb
Z^{\mathrm{op}}}^{1}\), \(Z\) the regular right integer module, and \(U:C\to D\) the native
carrier lift. Let \(Q\) be the cokernel short complex of multiplication by four on \(Z\),
and let \(Q^U=U(Q)\). Let \(F\) be the actual lifted tensor functor with coefficient \(B\),
\(T=F(Q_1^U)\), and \(w=[\operatorname{up}(1),\operatorname{up}(1)]\in T\) the original
balanced unit word. Let \(c:T\to\operatorname{Tor}_1^{H}(Q_3,B)\) be the class map supplied
by the native projective presentation, and let \(p:T\to B\) be the integer-coordinate probe.
The original working carrier height is \(H=1\).

Let \(c\) and \(\partial^1\) be the height-one class map and boundary, \(\partial^2\) the
height-two boundary, \(H_1\) the Tor height chart, and \(e_T\) the tensor height chart.


Here \(U_2:D\to\mathsf{Mod}_{\mathbb Z^{\mathrm{op}}}^{2}\) is the native carrier lift from
height one to height two.
\[
\partial^2\circ H_1\circ U_2(c)=e_T\circ U_2(\partial^1)\circ U_2(c).
\]

The equation uses the same genuine class and the same original signed boundary at both
heights.

Source: derived here. -/
theorem larger_height_boundary :
    (ModuleCat.uliftFunctor.{2, 1} ℤᵐᵒᵖ).map classMap ≫
        (ModuleCat.BalancedTensorRight.torHeightIsoAt.{2, 1, 0, 0, 0, 0}
          ℤ ℤ (ZMod 4) 1).hom.app Q.X₃ ≫
        ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{2, 0, 0, 0, 0}
          ℤ ℤ (ZMod 4) Q shortExact =
      (ModuleCat.uliftFunctor.{2, 1} ℤᵐᵒᵖ).map classMap ≫
        (ModuleCat.uliftFunctor.{2, 1} ℤᵐᵒᵖ).map
        (ModuleCat.BalancedTensorRight.torBoundaryToTensorAt.{1, 0, 0, 0, 0}
          ℤ ℤ (ZMod 4) Q shortExact) ≫
        (ModuleCat.BalancedTensorRight.tensorHeightFacadeIsoAt.{2, 1, 0, 0, 0, 0}
          ℤ ℤ (ZMod 4)).hom.app Q.X₁ := by
  exact congrArg (fun f => (ModuleCat.uliftFunctor.{2, 1} ℤᵐᵒᵖ).map classMap ≫ f)
    (ModuleCat.BalancedTensorRight.torBoundaryToTensorAt_height.{2, 1, 0, 0, 0, 0}
      ℤ ℤ (ZMod 4) Q shortExact)

end IndependentCarrierTorTorsion
