/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PeriodicTower

/-!
# Original coefficient maps of the finite-pole periodic tower

Compatible maps of the original graded mixed complexes induce maps on
every shifted completed pole stage. Their column-shift square and the
native shift-addition naturality give an actual morphism of the periodic
towers. The corresponding colimit map retains each original stage map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (K L : ℤ → CochainComplex C ℤ)
  (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1))
  (η : ∀ w : ℤ, Cochain (L w) (L (w + 1)) (-1))
  (f : ∀ w : ℤ, K w ⟶ L w) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hc' : ∀ w : ℤ, δ (-1) 0 (η w) = 0)
  (hs' : ∀ w : ℤ,
    (η w).comp (η (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)
  (hf : ∀ (w a b : ℤ) (h : a + (-1 : ℤ) = b),
    (ε w).v a b h ≫ (f (w + 1)).f b = (f w).f a ≫ (η w).v a b h)

local notation "NK" q => weightedProductComplex K ε hc hs q
local notation "NL" q => weightedProductComplex L η hc' hs' q
local notation "M" q => weightedProductComplexMap K L ε η f hc hs hc' hs' hf q

/-- **Original coefficient map on a completed pole stage.**

Let $C$ be preadditive with countable products. Let $K_w,L_w$ have closed square-zero
degree-$-1$ operators and let $f_w:K_w\to L_w$ commute with them. Let $m_q:N_q(K)\to N_q(L)$ be
the original weighted product map, with stages $T_p^K(r)=N_{p-r}(K)[2r]$,
$T_p^L(r)=N_{p-r}(L)[2r]$ and transitions $t^K,t^L$. Assume the displayed colimits exist when
they occur. Let $\Phi_p$ be the original tower morphism with component $m_{p-r}[2r]$. When the
colimits exist, put $\operatorname{Per}_p^K=\operatorname{colim}_rT_p^K(r)$ and
$\operatorname{Per}_p^L=\operatorname{colim}_rT_p^L(r)$, with original legs $\iota^K_{p,r}$ and
$\iota^L_{p,r}$.

The actual coefficient map at pole order $r$ is $f_{p,r}=m_{p-r}[2r]:T_p^K(r)\to T_p^L(r)$.

Source: derived here. -/
def periodicStageMap (r : ℕ) :
    periodicStage K ε p hc hs r ⟶ periodicStage L η p hc' hs' r :=
  (CochainComplex.shiftFunctor C (2 * (r : ℤ))).map (M (p - (r : ℤ)))

/-- **Original coefficient square between pole stages.**

Let $C$ be preadditive with countable products. Let $K_w,L_w$ have closed square-zero
degree-$-1$ operators and let $f_w:K_w\to L_w$ commute with them. Let $m_q:N_q(K)\to N_q(L)$ be
the original weighted product map, with stages $T_p^K(r)=N_{p-r}(K)[2r]$,
$T_p^L(r)=N_{p-r}(L)[2r]$ and transitions $t^K,t^L$. Assume the displayed colimits exist when
they occur. Let $\Phi_p$ be the original tower morphism with component $m_{p-r}[2r]$. When the
colimits exist, put $\operatorname{Per}_p^K=\operatorname{colim}_rT_p^K(r)$ and
$\operatorname{Per}_p^L=\operatorname{colim}_rT_p^L(r)$, with original legs $\iota^K_{p,r}$ and
$\iota^L_{p,r}$.

The original coefficient square is $f_{p,r+1}t^K_{p,r}=t^L_{p,r}f_{p,r}$, with the native
shift-addition charts.

Source: derived here. -/
theorem periodicTransition_naturality (r : ℕ) :
    periodicStageMap K L ε η f p hc hs hc' hs' hf r ≫
        periodicTransition L η p hc' hs' r =
      periodicTransition K ε p hc hs r ≫
        periodicStageMap K L ε η f p hc hs hc' hs' hf (r + 1) := by
  let q : ℤ := p - ((r + 1 : ℕ) : ℤ)
  let S := CochainComplex.shiftFunctor C (2 * (r : ℤ))
  let S' := CochainComplex.shiftFunctor C (2 * ((r + 1 : ℕ) : ℤ))
  let eK : NK (p - (r : ℤ)) ⟶ NK (q + 1) :=
    eqToHom (congrArg (fun w : ℤ => NK w) (by dsimp [q]; omega))
  let eL : NL (p - (r : ℤ)) ⟶ NL (q + 1) :=
    eqToHom (congrArg (fun w : ℤ => NL w) (by dsimp [q]; omega))
  let uK := weightedColumnShiftHom K ε hc hs q
  let uL := weightedColumnShiftHom L η hc' hs' q
  let a := (CochainComplex.shiftFunctorAdd' C 2 (2 * (r : ℤ))
    (2 * ((r + 1 : ℕ) : ℤ)) (by omega)).inv
  have he : M (p - (r : ℤ)) ≫ eL = eK ≫ M (q + 1) :=
    eqToHom_naturality (fun w : ℤ => M w) (by dsimp [q]; omega)
  have hu : M (q + 1) ≫ uL = uK ≫
      (CochainComplex.shiftFunctor C (2 : ℤ)).map (M q) :=
    (weightedColumnShiftHom_naturality K L f q ε η hc hs hc' hs' hf).symm
  have ha : S.map ((CochainComplex.shiftFunctor C (2 : ℤ)).map (M q)) ≫ a.app (NL q) =
      a.app (NK q) ≫ S'.map (M q) :=
    a.naturality (M q)
  change S.map (M (p - (r : ℤ))) ≫ S.map eL ≫ S.map uL ≫ a.app (NL q) =
    (S.map eK ≫ S.map uK ≫ a.app (NK q)) ≫ S'.map (M q)
  calc
    _ = S.map (M (p - (r : ℤ)) ≫ eL ≫ uL) ≫ a.app (NL q) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = S.map (eK ≫ M (q + 1) ≫ uL) ≫ a.app (NL q) := by
      simpa only [Category.assoc] using
        congrArg (fun m => S.map (m ≫ uL) ≫ a.app (NL q)) he
    _ = S.map (eK ≫ uK ≫
        (CochainComplex.shiftFunctor C (2 : ℤ)).map (M q)) ≫ a.app (NL q) := by
      simpa only [Category.assoc] using
        congrArg (fun m => S.map (eK ≫ m) ≫ a.app (NL q)) hu
    _ = S.map eK ≫ S.map uK ≫
        (S.map ((CochainComplex.shiftFunctor C (2 : ℤ)).map (M q)) ≫ a.app (NL q)) := by
      simp only [Functor.map_comp, Category.assoc]
    _ = S.map eK ≫ S.map uK ≫ (a.app (NK q) ≫ S'.map (M q)) := by rw [ha]
    _ = _ := by simp only [Category.assoc]

/-- **Actual morphism of periodic cochain towers.**

Let $C$ be preadditive with countable products. Let $K_w,L_w$ have closed square-zero
degree-$-1$ operators and let $f_w:K_w\to L_w$ commute with them. Let $m_q:N_q(K)\to N_q(L)$ be
the original weighted product map, with stages $T_p^K(r)=N_{p-r}(K)[2r]$,
$T_p^L(r)=N_{p-r}(L)[2r]$ and transitions $t^K,t^L$. Assume the displayed colimits exist when
they occur. Let $\Phi_p$ be the original tower morphism with component $m_{p-r}[2r]$. When the
colimits exist, put $\operatorname{Per}_p^K=\operatorname{colim}_rT_p^K(r)$ and
$\operatorname{Per}_p^L=\operatorname{colim}_rT_p^L(r)$, with original legs $\iota^K_{p,r}$ and
$\iota^L_{p,r}$.

The original stage maps give the actual tower morphism $\Phi_p:T_p^K\to T_p^L$, with component
$f_{p,r}$.

Source: derived here. -/
def periodicTowerMap : periodicTower K ε p hc hs ⟶ periodicTower L η p hc' hs' :=
  NatTrans.ofSequence (periodicStageMap K L ε η f p hc hs hc' hs' hf)
    (fun r => by
      simpa only [periodicTower_map_succ] using
        (periodicTransition_naturality K L ε η f p hc hs hc' hs' hf r).symm)

/-- **Original coefficient map on the finite-pole periodic object.**

Let $C$ be preadditive with countable products. Let $K_w,L_w$ have closed square-zero
degree-$-1$ operators and let $f_w:K_w\to L_w$ commute with them. Let $m_q:N_q(K)\to N_q(L)$ be
the original weighted product map, with stages $T_p^K(r)=N_{p-r}(K)[2r]$,
$T_p^L(r)=N_{p-r}(L)[2r]$ and transitions $t^K,t^L$. Assume the displayed colimits exist when
they occur. Let $\Phi_p$ be the original tower morphism with component $m_{p-r}[2r]$. When the
colimits exist, put $\operatorname{Per}_p^K=\operatorname{colim}_rT_p^K(r)$ and
$\operatorname{Per}_p^L=\operatorname{colim}_rT_p^L(r)$, with original legs $\iota^K_{p,r}$ and
$\iota^L_{p,r}$.

Assume the displayed colimits exist. The actual map is $\operatorname{Per}(f)_p =
\operatorname{colim}\Phi_p:\operatorname{Per}_p(K)\to\operatorname{Per}_p(L)$.

Source: derived here. -/
def periodicComplexMap [HasColimit (periodicTower K ε p hc hs)]
    [HasColimit (periodicTower L η p hc' hs')] :
    periodicComplex K ε p hc hs ⟶ periodicComplex L η p hc' hs' :=
  colimit.desc (periodicTower K ε p hc hs)
    (Cocone.mk (periodicComplex L η p hc' hs')
      (periodicTowerMap K L ε η f p hc hs hc' hs' hf ≫
        (colimit.cocone (periodicTower L η p hc' hs')).ι))

/-- **Original pole-stage readout of the periodic coefficient map.**

Let $C$ be preadditive with countable products. Let $K_w,L_w$ have closed square-zero
degree-$-1$ operators and let $f_w:K_w\to L_w$ commute with them. Let $m_q:N_q(K)\to N_q(L)$ be
the original weighted product map, with stages $T_p^K(r)=N_{p-r}(K)[2r]$,
$T_p^L(r)=N_{p-r}(L)[2r]$ and transitions $t^K,t^L$. Assume the displayed colimits exist when
they occur. Let $\Phi_p$ be the original tower morphism with component $m_{p-r}[2r]$. When the
colimits exist, put $\operatorname{Per}_p^K=\operatorname{colim}_rT_p^K(r)$ and
$\operatorname{Per}_p^L=\operatorname{colim}_rT_p^L(r)$, with original legs $\iota^K_{p,r}$ and
$\iota^L_{p,r}$.

The actual colimit map retains every stage:
$\operatorname{Per}(f)_p\iota^K_{p,r}=\iota^L_{p,r}f_{p,r}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem periodicComplexMap_ι [HasColimit (periodicTower K ε p hc hs)]
    [HasColimit (periodicTower L η p hc' hs')] (r : ℕ) :
    colimit.ι (periodicTower K ε p hc hs) r ≫
        periodicComplexMap K L ε η f p hc hs hc' hs' hf =
      periodicStageMap K L ε η f p hc hs hc' hs' hf r ≫
        colimit.ι (periodicTower L η p hc' hs') r :=
  colimit.ι_desc _ _

end CochainComplex.NegativeCyclic
