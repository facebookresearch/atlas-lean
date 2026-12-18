/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordLeftLimitHypotheses
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# A nonzero polynomial coefficient boundary from split coefficient rows

Let \(R\) be any commutative ring and \(A=R[X]\). Use the split module rows
\[
0\to A\to A\oplus A\to A\to0,\qquad 0\to0\to A\to A\to0.
\]
All three first-row endomorphisms are multiplication by \(X\), diagonally in
the middle. The length-one word has middle component \(n\mapsto(an,0)\)
and last component zero. The rows split as modules, while this off-diagonal
word need not respect a splitting of the triangular coefficient towers.

The actual boundary of the last-kernel point \((0,1)\) is the class of \(-a\)
in the first relation quotient. Evaluation at \(X=1\) proves that it is
nonzero when \(a\ne0\). All homogeneous left limits are proved zero by the
published polynomial coefficient-shift result. Hence the actual last limit
coefficient map fails to be epic. No field, domain or flatness assumption is
made on \(R\).

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient

variable (R : Type uR) [CommRing R]

/-- **The actual regular polynomial module.** For a commutative ring \(R\),
let \(A=R[X]\) and use its regular \(A\)-module:
\[
P=A\in\operatorname{ModuleCat}(A).
\]

Source: derived here. -/
abbrev P := SequentialPolynomial.regular R

/-- **The actual zero coefficient module.** For \(A=R[X]\), use the bottom
submodule of its regular module:
\[
Z=\{0\}\subseteq A.
\]

Source: derived here. -/
abbrev Z : ModuleCat.{uR} (Polynomial R) :=
  ModuleCat.of (Polynomial R) (⊥ : Submodule (Polynomial R) (Polynomial R))

/-- **The split first coefficient injection.** For \(A=R[X]\),
\[
i:A\to A\times A,\qquad i(p)=(p,0).
\]

Source: derived here. -/
def inclusion : P R ⟶ PeriodTwo.middle (P R) (P R) :=
  ModuleCat.ofHom ((LinearMap.id : Polynomial R →ₗ[Polynomial R] Polynomial R).prod 0)

/-- **The split last coefficient section.** For \(A=R[X]\),
\[
s:A\to A\times A,\qquad s(p)=(0,p).
\]

Source: derived here. -/
def sectionMap : P R ⟶ PeriodTwo.middle (P R) (P R) :=
  ModuleCat.ofHom ((0 : Polynomial R →ₗ[Polynomial R] Polynomial R).prod LinearMap.id)

/-- **The original split polynomial coefficient row.** For \(A=R[X]\),
\[
M_\bullet=(A\xrightarrow{p\mapsto(p,0)}A\times A\xrightarrow{(p,q)\mapsto q}A).
\]

Source: derived here. -/
def Mrow : ShortComplex (ModuleCat.{uR} (Polynomial R)) :=
  ShortComplex.mk (inclusion R) (PeriodTwo.second (P R) (P R)) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl)

/-- **The actual splitting of the polynomial coefficient row.** For \(A=R[X]\),
the two original pair projections and the section \(p\mapsto(0,p)\) satisfy
\[
ir=1,\quad sg=1,\quad ri+gs=1.
\]

Source: derived here. -/
def MrowSplitting : (Mrow R).Splitting where
  r := PeriodTwo.first (P R) (P R)
  s := sectionMap R
  f_r := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  s_g := by apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; rfl
  id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (x.1, 0) + (0, x.2) = x
    simp

/-- **The original second polynomial coefficient row.** For \(A=R[X]\),
\[
N_\bullet=(Z\xrightarrow{0}A\xrightarrow{1}A),\qquad Z=\{0\}.
\]

Source: derived here. -/
def Nrow : ShortComplex (ModuleCat.{uR} (Polynomial R)) :=
  ShortComplex.mk (0 : Z R ⟶ P R) (𝟙 (P R)) (by simp)

/-- **The second polynomial coefficient row is short exact.** For every
commutative \(R\),
\[
0\to Z\to A\xrightarrow{1}A\to0.
\]
The zero module is the actual bottom submodule, so its injection is monic.

Source: derived here. -/
theorem Nrow_shortExact : (Nrow R).ShortExact := by
  apply ShortComplex.ShortExact.mk'
  · apply (ShortComplex.moduleCat_exact_iff (Nrow R)).2
    intro x hx
    refine ⟨0, ?_⟩
    exact hx.symm
  · apply (ModuleCat.mono_iff_injective _).2
    intro x y _
    apply Subtype.ext
    exact (Submodule.mem_bot.1 x.property).trans (Submodule.mem_bot.1 y.property).symm
  · infer_instance

/-- **The original diagonal polynomial endomorphism.** For \(A=R[X]\),
\[
t_1=t_3=X,\qquad t_2=\operatorname{diag}(X,X)
\]
is an endomorphism of the actual split coefficient row.

Source: derived here. -/
def tRow : Mrow R ⟶ Mrow R where
  τ₁ := SequentialPolynomial.scalar R Polynomial.X
  τ₂ := PeriodTwo.pairMap (SequentialPolynomial.scalar R Polynomial.X)
    (SequentialPolynomial.scalar R Polynomial.X)
  τ₃ := SequentialPolynomial.scalar R Polynomial.X
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (Polynomial.X * x, 0) = (Polynomial.X * x, Polynomial.X * 0)
    simp
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The actual off-diagonal scalar word.** For \(a\in R\), let
\[
w_1=0,\qquad w_2(n)=(an,0),\qquad w_3=0
\]
be a morphism from \(N_\bullet\) to \(M_\bullet\), using \(a\) as a constant
polynomial. Its middle map is allowed to be non-monic.

Source: derived here. -/
def word (a : R) : Nrow R ⟶ Mrow R where
  τ₁ := 0
  τ₂ := ModuleCat.ofHom ((SequentialPolynomial.scalar R (Polynomial.C a)).hom.prod 0)
  τ₃ := 0
  comm₁₂ := by simp [Nrow]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

/-- **The actual period-one polynomial coefficient data.** For \(a\in R\),
use the two original short exact rows, the diagonal \(X\)-endomorphism and
\[
w:\operatorname{Fin}(1)\to\operatorname{Hom}(N_\bullet,M_\bullet),
\qquad w_0=w(a).
\]
The coefficient rows split, while the word has an actual off-diagonal term.

Source: derived here. -/
def coefficients (a : R) : CoefficientSequence.{uR, uR} (Polynomial R) 1 where
  M := Mrow R
  N := Nrow R
  hM := (MrowSplitting R).shortExact
  hN := Nrow_shortExact R
  t := tRow R
  w := fun _ => word R a

/-- **The actual first homogeneous polynomial limit is zero.** For the
coefficient data attached to \(a\in R\),
\[
\lim T(M_1,t_1)=\lim T(A,X)=0.
\]
This is the published coefficient-shift theorem over arbitrary commutative \(R\).

Source: derived here. -/
theorem firstLeft_isZero (a : R) :
    IsZero (limit (PeriodTwo.leftTower (coefficients R a).M.X₁ (coefficients R a).t.τ₁)) :=
  PeriodTwo.positiveLeft_isZero R

/-- **The actual middle homogeneous polynomial limit is zero.** For the
coefficient data attached to \(a\),
\[
\lim T(A\times A,\operatorname{diag}(X,X))=0.
\]
The two original pair projections reduce it to the proved polynomial left limit.

Source: derived here. -/
theorem middleLeft_isZero (a : R) :
    IsZero (limit (PeriodTwo.leftTower (coefficients R a).M.X₂ (coefficients R a).t.τ₂)) :=
  leftLimit_pair_isZero (P R) (P R) _ _
    (PeriodTwo.positiveLeft_isZero R) (PeriodTwo.positiveLeft_isZero R)

/-- **The actual last homogeneous polynomial limit is zero.** For \(a\in R\),
\[
\lim T(M_3,t_3)=\lim T(A,X)=0.
\]

Source: derived here. -/
theorem lastLeft_isZero (a : R) :
    IsZero (limit (PeriodTwo.leftTower (coefficients R a).M.X₃ (coefficients R a).t.τ₃)) :=
  PeriodTwo.positiveLeft_isZero R

/-- **The original last-kernel point before its native lift.** For \(a\in R\),
\[
u:A\to M_3\times N_3,\qquad u(p)=(0,p).
\]
The actual last word is zero, so this point is killed by the last relation.

Source: derived here. -/
def lastPair (a : R) : P R ⟶ (coefficients R a).pairRow.X₃ := sectionMap R

/-- **The actual last pair satisfies the last finite relation.** For \(a\in R\),
\[
u\rho_3=0.
\]

Source: derived here. -/
theorem lastPair_relation_zero (a : R) :
    lastPair R a ≫ (coefficients R a).relation₃ = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  simp [lastPair, coefficients, word, tRow, finiteRelation, sectionMap,
    Fin.sum_univ_one, End.one_asHom, SequentialPolynomial.scalar_apply]

/-- **The actual native last-kernel point.** For \(a\in R\), the original pair
\(u(p)=(0,p)\) gives the native lift
\[
x:A\to\ker\rho_3,\qquad x\iota_3=u.
\]

Source: derived here. -/
def lastKernelPoint (a : R) : P R ⟶ kernel (coefficients R a).relation₃ :=
  kernel.lift _ (lastPair R a) (lastPair_relation_zero R a)

/-- **The actual middle coefficient primitive.** For \(a\in R\), use
\[
y:A\to M_2\times N_2,\qquad y(p)=((0,0),p).
\]

Source: derived here. -/
def middlePrimitive (a : R) : P R ⟶ (coefficients R a).pairRow.X₂ :=
  ModuleCat.ofHom ((0 : (P R) →ₗ[Polynomial R] (coefficients R a).M.X₂).prod LinearMap.id)

/-- **The actual first coefficient primitive has the positive snake sign.**
For \(a\in R\),
\[
z:A\to M_1=A,\qquad z(p)=-ap.
\]

Source: derived here. -/
def firstPrimitive (a : R) : P R ⟶ (coefficients R a).M.X₁ :=
  -SequentialPolynomial.scalar R (Polynomial.C a)

/-- **The actual middle primitive lifts the last native pair.** For \(a\in R\),
\[
yP.g=x\iota_3.
\]

Source: derived here. -/
theorem middlePrimitive_last (a : R) :
    middlePrimitive R a ≫ (coefficients R a).pairRow.g =
      lastKernelPoint R a ≫ kernel.ι (coefficients R a).relation₃ := by
  rw [lastKernelPoint, kernel.lift_ι]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  rfl

/-- **The actual first primitive gives the original relation defect.**
For \(a\in R\),
\[
zM.f=y\rho_2.
\]
Both sides send \(p\) to \((-ap,0)\).

Source: derived here. -/
theorem firstPrimitive_middle (a : R) :
    firstPrimitive R a ≫ (coefficients R a).M.f =
      middlePrimitive R a ≫ (coefficients R a).relation₂ := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  simp [firstPrimitive, middlePrimitive, coefficients, word, tRow, Mrow,
    inclusion, finiteRelation, Fin.sum_univ_one, End.one_asHom,
    SequentialPolynomial.scalar_apply]

/-- **The actual polynomial boundary is the class of the negative scalar.**
For every commutative \(R\) and \(a\in R\), the original native point satisfies
\[
x\partial=z\pi_1=(-a)\pi_1.
\]
This follows from the proved actual primitive squares.

Source: derived here. -/
theorem boundary_point (a : R) :
    lastKernelPoint R a ≫ (coefficients R a).boundary (by decide) =
      firstPrimitive R a ≫ cokernel.π (coefficients R a).relation₁ :=
  (coefficients R a).boundary_eq (by decide) (lastKernelPoint R a)
    (middlePrimitive R a) (firstPrimitive R a)
    (middlePrimitive_last R a) (firstPrimitive_middle R a)

/-- **The actual evaluation coefficient module.** For \(A=R[X]\), use the
native restricted module structure on \(R\) defined by
\[
p\cdot r=p(1)r.
\]
This is restriction through the actual evaluation ring homomorphism.

Source: derived here. -/
def evaluationModule : Module (Polynomial R) R :=
  Module.compHom R (Polynomial.evalRingHom 1)

attribute [local instance] evaluationModule

/-- **The actual evaluation target.** For \(A=R[X]\), let
\[
E=R\in\operatorname{ModuleCat}(A),\qquad p\cdot r=p(1)r.
\]

Source: derived here. -/
abbrev evaluationTarget : ModuleCat.{uR} (Polynomial R) := ModuleCat.of (Polynomial R) R

/-- **The actual evaluation coefficient map.** For \(A=R[X]\), the map
\[
e:A\to E,\qquad e(p)=p(1)
\]
is \(A\)-linear for the displayed evaluation-module structure.

Source: derived here. -/
def evaluation : P R ⟶ evaluationTarget R := ModuleCat.ofHom
  { toFun := Polynomial.eval 1
    map_add' := by intro p q; exact Polynomial.eval_add
    map_smul' := by
      intro p q
      change Polynomial.eval 1 (p * q) = Polynomial.eval 1 p * Polynomial.eval 1 q
      exact Polynomial.eval_mul }

/-- **Evaluation kills the original first finite relation.** For \(a\in R\),
\(\rho_1(p,z)=p-Xp\), so
\[
\rho_1e=0.
\]
No division or domain property is used.

Source: derived here. -/
theorem relation_evaluation_zero (a : R) :
    (coefficients R a).relation₁ ≫ evaluation R = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  simp [coefficients, word, tRow, finiteRelation, evaluation, Fin.sum_univ_one,
    End.one_asHom, SequentialPolynomial.scalar_apply, Polynomial.eval_sub,
    Polynomial.eval_mul]

/-- **The actual scalar residue on the first relation quotient.** For \(a\in R\),
evaluation descends to the native quotient:
\[
\bar e:\operatorname{coker}\rho_1\to E,\qquad \pi_1\bar e=e.
\]

Source: derived here. -/
def residue (a : R) : cokernel (coefficients R a).relation₁ ⟶ evaluationTarget R :=
  cokernel.desc _ (evaluation R) (relation_evaluation_zero R a)

/-- **The actual boundary residue is the negative scalar coefficient.**
For \(a\in R\),
\[
x\partial\bar e=ze,
\]
with the original native point \(x\) and \(z(p)=-ap\).

Source: derived here. -/
theorem boundary_residue (a : R) :
    (lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)) ≫ residue R a =
      firstPrimitive R a ≫ evaluation R := by
  rw [boundary_point, Category.assoc, residue, cokernel.π_desc]

/-- **The original boundary residue at one.** For \(a\in R\),
\[
\bar e\bigl(\partial(x(1))\bigr)=-a.
\]
This is a value of the actual native boundary, not a prescribed boundary model.

Source: derived here. -/
theorem boundary_residue_one (a : R) :
    ((lastKernelPoint R a ≫ (coefficients R a).boundary (by decide)) ≫
      residue R a).hom (1 : Polynomial R) = -a := by
  have h := congrArg (fun f => f.hom (1 : Polynomial R)) (boundary_residue R a)
  simpa [firstPrimitive, evaluation, SequentialPolynomial.scalar_apply] using h

/-- **A nonzero scalar gives a genuine nonzero coefficient boundary.**
For every commutative \(R\) and \(a\ne0\),
\[
\partial\ne0.
\]
Evaluation at one detects the actual class \(-a\); zero divisors are allowed.

Source: derived here. -/
theorem boundary_ne_zero (a : R) (ha : a ≠ 0) :
    (coefficients R a).boundary (by decide) ≠ 0 := by
  intro h
  have he := boundary_residue_one R a
  rw [h, comp_zero, zero_comp] at he
  change (0 : R) = -a at he
  exact ha (neg_eq_zero.1 he.symm)

/-- **The actual last finite-word limit map fails to be epic.** For every
commutative \(R\) and \(a\ne0\), all original homogeneous left limits are
proved zero, yet
\[
\neg\operatorname{Epi}(\ell_{23}:\lim B_2\to\lim B_3).
\]
The nonzero actual coefficient boundary obstructs surjectivity.

Source: derived here. -/
theorem lastLimitMap_not_epi (a : R) (ha : a ≠ 0) :
    ¬ Epi ((coefficients R a).limitMap₂₃ (by decide)) := by
  intro h
  letI : Epi ((coefficients R a).limitMap₂₃ (by decide)) := h
  have hz := zero_of_epi_comp ((coefficients R a).limitMap₂₃ (by decide))
    ((coefficients R a).limitMap_limitBoundary (by decide)
      (middleLeft_isZero R a) (lastLeft_isZero R a))
  have hδ : (coefficients R a).boundary (by decide) = 0 :=
    zero_of_epi_comp
      (finiteLimitNativeKernelIso _ _ _ 1 (by decide)
        (fun i => ((coefficients R a).w i).τ₃) (lastLeft_isZero R a)).hom hz
  exact boundary_ne_zero R a ha hδ

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact.PolynomialCoefficient
