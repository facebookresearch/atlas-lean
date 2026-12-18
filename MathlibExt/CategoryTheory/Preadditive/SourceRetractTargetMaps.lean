/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractComparisonCokernel

/-!
# Original coefficient-linear target maps of source retract groups

For an original split source retract and coefficient map \(\rho\), every
actual target morphism \(g:Z\to W\) gives opposite-coefficient-linear maps
\(f\mapsto g\circ f\) on both original Hom groups. The same map restricts
to their actual source restriction kernels.

These are the linear maps of the existing postcomposition characteristics.
Their coefficient compatibility is earned from categorical associativity
with the original opposite source coefficient action.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y : C} (r : Retract X Y)
  {A : Type uA} [Ring A]
  (ρ : A →+* Subring.centralizer ({retractEndProjector r} : Set (End Y)))
  {Z W T : C}

/-- **Every actual target morphism acts linearly on the original larger source group.**
For \(g:Z\to W\), send \(f:Y\to Z\) to \(g\circ f\). Its actual
opposite coefficient action commutes with this map by associativity.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The constructed map is \(P_g:H_Z \to_{A^{ \mathrm{op}}}H_W\), \(f \mapsto g \circ f\).

Source: derived here.
-/
def largerSourceTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ W) := by
  letI := largerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  exact
    { toFun := fun f => f ≫ g
      map_add' := fun f k => Preadditive.add_comp Y Z W f k g
      map_smul' := fun a f => by
        change ((ρ a.unop).val.asHom ≫ f) ≫ g = (ρ a.unop).val.asHom ≫ (f ≫ g)
        exact Category.assoc _ _ _ }

/-- **The actual larger target map retains the original postcomposition value.**
Its value at \(f\) is the original composite \(g\circ f\).

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For \(f \in H_Z\), the exact value is \(P_gf=g \circ f \in H_W\).

Source: derived here.
-/
theorem largerSourceTargetMap_apply (g : Z ⟶ W) (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    largerSourceTargetMap r ρ g f = f ≫ g := rfl

/-- **Every actual target morphism acts linearly on the original smaller source group.**
The same target postcomposition uses the actual compressed source coefficient
endomorphism on \(X\), with compatibility again earned by associativity.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The constructed map is \(Q_g:M_Z \to_{A^{ \mathrm{op}}}M_W\), \(a \mapsto g \circ a\), using
the actual compressed source action.

Source: derived here.
-/
def smallerSourceTargetMap (g : Z ⟶ W) :
    letI := smallerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r W ρ
    (X ⟶ Z) →ₗ[Aᵐᵒᵖ] (X ⟶ W) := by
  letI := smallerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r W ρ
  exact
    { toFun := fun f => f ≫ g
      map_add' := fun f k => Preadditive.add_comp X Z W f k g
      map_smul' := fun a f => by
        change ((retractCentralizerAction r (ρ a.unop)).asHom ≫ f) ≫ g =
          (retractCentralizerAction r (ρ a.unop)).asHom ≫ (f ≫ g)
        exact Category.assoc _ _ _ }

/-- **The actual smaller target map retains the original postcomposition value.**
Its value at \(f:X\to Z\) is the original composite \(g\circ f\).

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For \(a \in M_Z\), the exact value is \(Q_ga=g \circ a \in M_W\).

Source: derived here.
-/
theorem smallerSourceTargetMap_apply (g : Z ⟶ W) (f : X ⟶ Z) :
    letI := smallerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r W ρ
    smallerSourceTargetMap r ρ g f = f ≫ g := rfl

/-- **The original source restriction commutes with the actual target map.**
This is the coefficient-linear form of the existing original restriction
postcomposition square, with the same retract and source coefficients.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The original coefficient-linear square is \(R_W \circ P_g=Q_g \circ R_Z:H_Z \to_{A^{
\mathrm{op}}}M_W\).

Source: derived here.
-/
theorem restrictSourceCoefficients_targetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    (restrictSourceCoefficients r W ρ).comp (largerSourceTargetMap r ρ g) =
      (smallerSourceTargetMap r ρ g).comp (restrictSourceCoefficients r Z ρ) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  apply LinearMap.ext
  intro f
  exact (Category.assoc _ _ _).symm

/-- **The original source extension commutes with the actual target map.**
This is the coefficient-linear form of the existing original extension
postcomposition square, with its actual retraction arrow unchanged.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The original coefficient-linear square is \(E_W \circ Q_g=P_g \circ E_Z:M_Z \to_{A^{
\mathrm{op}}}H_W\).

Source: derived here.
-/
theorem extendSourceCoefficients_targetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    (extendSourceCoefficients r W ρ).comp (smallerSourceTargetMap r ρ g) =
      (largerSourceTargetMap r ρ g).comp (extendSourceCoefficients r Z ρ) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  apply LinearMap.ext
  intro f
  exact (Category.assoc _ _ _).symm

/-- **The actual target map restricts to the original source restriction kernel.**
The existing restriction square proves kernel membership of every original
postcomposed kernel element. Use native linear-map restriction with that proof.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The actual restricted map is \(J_g:D_Z \to_{A^{ \mathrm{op}}}D_W\), with \( \underline{J_gk}=g
\circ \underline k\).

Source: derived here.
-/
def sourceRestrictionKernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    (restrictSourceCoefficients r Z ρ).ker →ₗ[Aᵐᵒᵖ]
      (restrictSourceCoefficients r W ρ).ker := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  exact (largerSourceTargetMap r ρ g).restrict (fun f hf => by
    change r.i ≫ (f ≫ g) = 0
    have h : r.i ≫ f = 0 := LinearMap.mem_ker.mp hf
    rw [← Category.assoc, h, zero_comp])

/-- **The original kernel target map retains its literal postcomposition value.**
For original \(f\in\ker R_Z\), its underlying larger morphism is \(g\circ f\).

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For \(k \in D_Z\), its exact underlying value is \( \underline{J_gk}=g \circ \underline k \in
H_W\).

Source: derived here.
-/
theorem sourceRestrictionKernelTargetMap_value (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    ∀ f : (restrictSourceCoefficients r Z ρ).ker,
      (sourceRestrictionKernelTargetMap r ρ g f).val = f.val ≫ g := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  intro f
  rfl

/-- **Actual target identities give the original larger identity map.**
The original target identity is identity under the coefficient-linear reader.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For the original target identity, \(P_{1_Z}=1_{H_Z}:H_Z \to_{A^{ \mathrm{op}}}H_Z\).

Source: derived here.
-/
theorem largerSourceTargetMap_id :
    letI := largerSourceCoefficients r Z ρ
    largerSourceTargetMap r ρ (𝟙 Z) = (LinearMap.id : (Y ⟶ Z) →ₗ[Aᵐᵒᵖ] (Y ⟶ Z)) := by
  letI := largerSourceCoefficients r Z ρ
  apply LinearMap.ext
  intro f
  exact Category.comp_id f

/-- **Actual target composition gives the original ordered linear-map composition.**
For \(g:Z\to W\) and \(k:W\to T\), first postcompose by \(g\), then by
\(k\). The linear maps retain this ordinary target composition order.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For the additional target morphism \(k:W \to T\), the exact ordered composition is \(P_{k
\circ g}=P_k \circ P_g:H_Z \to_{A^{ \mathrm{op}}}H_T\).

Source: derived here.
-/
theorem largerSourceTargetMap_comp (g : Z ⟶ W) (k : W ⟶ T) :
    letI := largerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := largerSourceCoefficients r T ρ
    largerSourceTargetMap r ρ (g ≫ k) =
      (largerSourceTargetMap r ρ k).comp (largerSourceTargetMap r ρ g) := by
  letI := largerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := largerSourceCoefficients r T ρ
  apply LinearMap.ext
  intro f
  exact (Category.assoc _ _ _).symm

/-- **The original complementary kernel part commutes with every actual target map.**
Postcomposition sends \(f-E(Rf)\) to the complementary part of \(g\circ f\).
The original restriction and extension arrows and coefficient structures
remain unchanged; subtraction and associativity earn the actual equality.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

The original kernel-part square is \(N_W \circ P_g=J_g \circ N_Z:H_Z \to_{A^{
\mathrm{op}}}D_W\).

Source: derived here.
-/
theorem sourceKernelPart_targetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    (sourceKernelPart r W ρ).comp (largerSourceTargetMap r ρ g) =
      (sourceRestrictionKernelTargetMap r ρ g).comp (sourceKernelPart r Z ρ) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change (f ≫ g) - r.r ≫ (r.i ≫ (f ≫ g)) = (f - r.r ≫ (r.i ≫ f)) ≫ g
  simp only [Preadditive.sub_comp, Category.assoc]

/-- **The actual source splitting is natural in the original target morphism.**
Under \(g:Z\to W\), its smaller coordinate is the original smaller target
map and its kernel coordinate is the actual restricted kernel target map.
This compares the original split charts directly, without supplied chart data.

Let \(C\) be preadditive with independent object and morphism universes, \(r=(i,e):X
\hookrightarrow Y\) a native retract with \(e \circ i=1_X\), and \(A\) a ring with \( \rho:A
\to \operatorname{Cent}(i \circ e)\). For a target \(T\), put \(H_T=
\operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\), \(R_Tf=f \circ i\), \(E_Ta=a
\circ e\), \(D_T= \ker R_T\), \(N_T=1-E_TR_T\), and \( \delta_T=(R_T,N_T)\), with their
original \(A^{ \mathrm{op}}\)-actions.

For \(g:Z \to W\), write \(P_g(f)=g \circ f\) on \(H_Z\), \(Q_g(a)=g \circ a\) on \(M_Z\), and
\(J_g=P_g|_{D_Z}:D_Z \to D_W\).

For \(f \in H_Z\), the exact split-chart equality is \( \delta_W(P_gf)=(Q_g(R_Zf),J_g(N_Zf))
\in M_W \times D_W\).

Source: derived here.
-/
theorem sourceHomSplitEquiv_targetMap (g : Z ⟶ W) (f : Y ⟶ Z) :
    letI := largerSourceCoefficients r Z ρ
    letI := smallerSourceCoefficients r Z ρ
    letI := largerSourceCoefficients r W ρ
    letI := smallerSourceCoefficients r W ρ
    sourceHomSplitEquiv r W ρ (largerSourceTargetMap r ρ g f) =
      (smallerSourceTargetMap r ρ g (sourceHomSplitEquiv r Z ρ f).1,
        sourceRestrictionKernelTargetMap r ρ g (sourceHomSplitEquiv r Z ρ f).2) := by
  letI := largerSourceCoefficients r Z ρ
  letI := smallerSourceCoefficients r Z ρ
  letI := largerSourceCoefficients r W ρ
  letI := smallerSourceCoefficients r W ρ
  rw [sourceHomSplitEquiv_apply, sourceHomSplitEquiv_apply]
  apply Prod.ext
  · exact congrArg (fun t => t f) (restrictSourceCoefficients_targetMap r ρ g)
  · exact congrArg (fun t => t f) (sourceKernelPart_targetMap r ρ g)

end CategoryTheory.Limits.WeightedKernel
