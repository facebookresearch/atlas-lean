/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceCofinalReturns
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialMappedDifferenceFiniteHomotopy
public import MathlibExtTest.CategoryTheory.Limits.Shapes.CofinalModTwoCoefficientControl

/-!
# Genuine integer and mod-two raw mapped-difference cokernel controls

For the native identity coefficient functor, the actual cofinal map on
raw mapped-difference cokernels carries the nonzero integer pulse class
to the original even-selected constant-one class. The raw native maps
retain both finite returns and arbitrary upper back choice. Reduction
to the zero-bonding mod-two tower kills the same original class, so
cofinal comparison does not assert faithfulness of coefficient change.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace MappedDifferenceCokernelIntegerModTwoControls

open CofinalIntegerCokernel (tower evenIndex even_monotone even_cofinal pulseClass
  pulseVector selectedOne)
open CofinalModTwoCoefficientControl (zeroTower reduceTower)

/-- **Actual identity-functor even cofinal cokernel Iso for the original integer tower.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero, the tower
$A_n=\mathbb Z$ with bond $2$, and $s(n)=2n$. The actual identity-functor construction gives
$e:\operatorname{coker}(D_A)\cong\operatorname{coker}(D_{s^*A})$,
with original finite-defect forward and least-upper back maps.

Source: derived here.
-/
def integerEvenIso :
    cokernel (sequentialDifference tower) ≅
      cokernel (sequentialDifference (even_monotone.functor.op ⋙ tower)) :=
  mappedDifferenceCofinalCokernelIso (𝟭 (ModuleCat.{0} ℤ))
    evenIndex even_monotone even_cofinal tower

/-- **The actual native even-cokernel projection carries the original pulse vector.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,s,e$ as above and the published vector $y=(1,0,1,0,\ldots)$.
The actual map satisfies $e(\pi_A(y))=\pi_{s^*A}(\mathbf1)$
on the original raw native cokernels, retaining the finite-defect map.

Source: derived here.
-/
theorem integerEvenIso_pulse_readout :
    integerEvenIso.hom.hom pulseClass =
      (cokernel.π (sequentialDifference (even_monotone.functor.op ⋙ tower))).hom selectedOne := by
  have h := congrArg (fun q => q.hom pulseVector)
    (mappedDifferenceCofinalCokernelMap_projection (𝟭 (ModuleCat.{0} ℤ))
      evenIndex even_monotone tower)
  simpa only [integerEvenIso, mappedDifferenceCofinalCokernelIso, Functor.id_map,
    ModuleCat.hom_comp, LinearMap.comp_apply, CofinalIntegerCokernel.pulseClass,
    sequentialLimOneπ, CofinalIntegerCokernel.even_defect_vector] using h

/-- **The actual native selected integer cokernel class is nonzero.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,s,e,y$ as above. The class $\pi_{s^*A}(\mathbf1)\ne0$
is the published selected constant-one class; the actual raw-cokernel Iso
retains this original class without inventing a new representative.

Source: derived here.
-/
theorem integerEvenIso_nonzero :
    integerEvenIso.hom.hom pulseClass ≠ 0 := by
  rw [integerEvenIso_pulse_readout]
  exact CofinalIntegerCokernel.selectedOneClass_nonzero

/-- **The actual native integer cofinal inverse returns the original nonzero class.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,s,e,y$ as above. The actual inverse satisfies
$e^{-1}(e([y]))=[y]$ on the chosen native cokernel objects, with $[y]\ne0$.

Source: derived here.
-/
theorem integerEvenIso_inverse_return :
    integerEvenIso.inv.hom (integerEvenIso.hom.hom pulseClass) = pulseClass ∧ pulseClass ≠ 0 := by
  constructor
  · have h := congrArg (fun q => q.hom pulseClass) integerEvenIso.hom_inv_id
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply] using h
  · exact CofinalIntegerCokernel.pulseClass_nonzero

/-- **Every monotone upper original integer choice gives the same raw-cokernel inverse.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,s,e$ as above, monotone $u$ and $n\le s(u(n))$.
The actual map of the original finite-defect back under the identity functor
equals $e^{-1}$, although its original product components can differ.

Source: derived here.
-/
theorem integerEvenIso_inverse_any (u : ℕ → ℕ) (hu : Monotone u)
    (hU : ∀ n, n ≤ evenIndex (u n)) :
    integerEvenIso.inv =
      mappedDifferenceBackCokernelMap (𝟭 (ModuleCat.{0} ℤ)) evenIndex u even_monotone hu hU tower :=
  mappedDifferenceCofinalCokernelIso_inv_any (𝟭 (ModuleCat.{0} ℤ)) evenIndex u even_monotone hu
    even_cofinal hU tower

/-- **The original reduction kills the genuine nonzero raw integer cokernel class.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,s,y$ as above and $B_n=\mathbb Z/2$ with successor bond zero.
The original reduction coefficient $\rho:A\to B$ satisfies
$[y]\ne0$ and $\operatorname{coker}(\rho)([y])=0$.
This is actual coefficient-class loss, not failure of the cofinal inverse.

Source: derived here.
-/
theorem reduction_kills_genuine_original_class :
    pulseClass ≠ 0 ∧
      (cokernel.map (sequentialDifference tower) (sequentialDifference zeroTower)
        (sequentialProductMap reduceTower) (sequentialProductMap reduceTower)
        (sequentialDifference_naturality reduceTower).symm).hom pulseClass = 0 := by
  exact CofinalModTwoCoefficientControl.actual_class_loss

/-- **Every original finite product homotopy retains this reduction's raw quotient map.**
Local setting: $C=\operatorname{ModuleCat}_{\mathbb Z}$ in universe zero,
$A_n=\mathbb Z$ has successor bond $2$, $s(n)=2n$, and
$[y]\ne0$ is the published alternating integer pulse class in $\operatorname{coker}D_A$.
The reduced tower $B_n=\mathbb Z/2$ has zero bonds and $\rho:A\to B$ is original reduction.
The raw maps $\lambda_{1,s},\mu_{1,s,t}$ give the actual identity-functor cofinal Iso $e$;
its forward map uses $Q_s$ and its inverse is any original monotone upper back.

Fix $C,A,B,\rho$ as above and arbitrary $H:P_A\to P_B$.
The actual mapped perturbation under the identity functor equals the original
raw reduction cokernel map, so it kills the same genuine nonzero integer class.

Source: derived here.
-/
theorem reduction_perturbation_kills_class
    (H : sequentialProduct tower ⟶ sequentialProduct zeroTower) :
    (mappedDifferencePerturbedCokernelMap (𝟭 (ModuleCat.{0} ℤ)) reduceTower H).hom
      pulseClass = 0 := by
  rw [mappedDifferencePerturbedCokernelMap_eq]
  exact CofinalModTwoCoefficientControl.reduction_kills_integer_class

end MappedDifferenceCokernelIntegerModTwoControls
