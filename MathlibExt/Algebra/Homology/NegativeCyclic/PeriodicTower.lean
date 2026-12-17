/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.ColumnShift
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public meta import Mathlib.Tactic

/-!
# The actual finite-pole periodic tower

The stage of pole order $r$ is $\mathsf{NC}(G,p-r)[2r]$. Its terms in
cochain degree $n$ are the completed coefficients with column index
$j\ge-r$, original weight $p+j$ and original degree $n-2j$.

The transition inserts zero in the new initial column. It is constructed
from the original two-degree column-shift map and the native shift
composition isomorphism. The colimit is the finite-pole periodic object;
it is kept distinct from an all-integer product total.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "NC" q => weightedProductComplex K ε hc hs q

/-- **Actual completed stage with finite pole order.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

For $r\in\mathbb N$, $T_p(r)=N_{p-r}[2r]$. Its degree-$n$ coordinates have original weights
$p+j$ and degrees $n-2j$ for $j\ge-r$.

Source: derived here. -/
def periodicStage (r : ℕ) : CochainComplex C ℤ :=
  (CochainComplex.shiftFunctor C (2 * (r : ℤ))).obj (NC (p - (r : ℤ)))

/-- **Original column transition between pole stages.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

The transition $t_{p,r}:T_p(r)\to T_p(r+1)$ is $u_{p-r-1}[2r]$, with the original weight
equality and native shift-addition chart.

Source: derived here. -/
def periodicTransition (r : ℕ) :
    periodicStage K ε p hc hs r ⟶ periodicStage K ε p hc hs (r + 1) :=
  (CochainComplex.shiftFunctor C (2 * (r : ℤ))).map
      (eqToHom (congrArg (fun q : ℤ => NC q)
        (by omega : p - (r : ℤ) = (p - ((r + 1 : ℕ) : ℤ)) + 1))) ≫
    (CochainComplex.shiftFunctor C (2 * (r : ℤ))).map
      (weightedColumnShiftHom K ε hc hs (p - ((r + 1 : ℕ) : ℤ))) ≫
    ((CochainComplex.shiftFunctorAdd' C 2 (2 * (r : ℤ))
        (2 * ((r + 1 : ℕ) : ℤ)) (by omega)).inv.app (NC (p - ((r + 1 : ℕ) : ℤ))))

/-- **Actual periodic cochain tower.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

The actual forward tower $T_p:\mathbb N\to\operatorname{Coch}(C)$ has objects $N_{p-r}[2r]$ and
successor arrows $t_{p,r}$.

Source: derived here. -/
def periodicTower : ℕ ⥤ CochainComplex C ℤ :=
  Functor.ofSequence (periodicTransition K ε p hc hs)

/-- **Original pole stage of the periodic tower.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

The actual tower object at $r$ is $T_p(r)=N_{p-r}[2r]$, with the original product differential
in that shift.

Source: derived here. -/
theorem periodicTower_obj (r : ℕ) :
    (periodicTower K ε p hc hs).obj r = periodicStage K ε p hc hs r :=
  rfl

/-- **Native periodic transition of the tower.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

The actual tower arrow $r\to r+1$ is the original shifted column insertion $t_{p,r}$.

Source: derived here. -/
theorem periodicTower_map_succ (r : ℕ) :
    (periodicTower K ε p hc hs).map (homOfLE (Nat.le_succ r)) =
      periodicTransition K ε p hc hs r :=
  Functor.ofSequence_map_homOfLE_succ _ _

/-- **Initial completed complex in the periodic tower.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

The original zero-shift comparison gives $\alpha_p:N_p\to T_p(0)$, retaining every original
completed coordinate.

Source: derived here. -/
def periodicInitial : NC p ⟶ periodicStage K ε p hc hs 0 := by
  simpa only [periodicStage, Nat.cast_zero, mul_zero, sub_zero] using
    (CochainComplex.shiftFunctorZero' C 0 rfl).inv.app (NC p)

/-- **Actual finite-pole periodic cochain object.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

Assume this sequential colimit exists. The actual finite-pole periodic object is
$\operatorname{Per}_p=\operatorname{colim}_{r\in\mathbb N}T_p(r)$.

Source: derived here. -/
def periodicComplex [HasColimit (periodicTower K ε p hc hs)] : CochainComplex C ℤ :=
  colimit (periodicTower K ε p hc hs)

/-- **Original negative-cyclic map into the periodic object.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

Assume $\operatorname{Per}_p$ exists. The original map is
$j_p=\iota_{p,0}\alpha_p:N_p\to\operatorname{Per}_p$.

Source: derived here. -/
def negativeToPeriodic [HasColimit (periodicTower K ε p hc hs)] :
    NC p ⟶ periodicComplex K ε p hc hs :=
  periodicInitial K ε p hc hs ≫ colimit.ι (periodicTower K ε p hc hs) 0

/-- **Original colimit transition relation.**

Let $C$ be preadditive with countable products. Original closed square-zero mixed cochains
define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_q:N_{q+1}\to N_q[2]$ be column insertion,
$T_p(r)=N_{p-r}[2r]$ the finite-pole stage and $t_{p,r}:T_p(r)\to T_p(r+1)$ its original shifted
column transition. When the colimit exists, write
$\operatorname{Per}_p=\operatorname{colim}_rT_p(r)$ and let $\iota_{p,r}$ be its legs.

Assume $\operatorname{Per}_p$ exists. Its original legs satisfy
$\iota_{p,r+1}t_{p,r}=\iota_{p,r}$ at every pole order.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem periodicTransition_colimit [HasColimit (periodicTower K ε p hc hs)] (r : ℕ) :
    periodicTransition K ε p hc hs r ≫ colimit.ι (periodicTower K ε p hc hs) (r + 1) =
      colimit.ι (periodicTower K ε p hc hs) r := by
  simpa only [periodicTower_map_succ] using
    colimit.w (periodicTower K ε p hc hs) (homOfLE (Nat.le_succ r))

end CochainComplex.NegativeCyclic
