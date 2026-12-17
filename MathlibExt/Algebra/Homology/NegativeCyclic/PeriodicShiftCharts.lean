/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.PeriodicTower
public import MathlibExt.CategoryTheory.Limits.SequentialTailIso

/-!
# The original pole-stage charts for periodic localization

The successor pole stage in weight $p+1$ is the two-degree shift of the
original pole stage in weight $p$. The comparison uses the native shift
addition isomorphism and the equality of the original weight indices.
Its transition square retains the original column insertion map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

universe u v

namespace CochainComplex.NegativeCyclic

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]
  (K : ℤ → CochainComplex C ℤ)

/-- **Transport of the original column map along equal degree indices.**

Let $C$ be preadditive with the displayed countable products and let $K_w$ be cochain complexes.
Put $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Let $u_{p;a,b}:N_{p+1}^a\to N_p^b$ be the original
column insertion for $a+2=b$, and let $e_a,e_b$ be the product identifications induced by equal
degree indices.

For $a+2=b$, $a'+2=b'$, $a=a'$ and $b=b'$, the original product identifications satisfy
$e_bu_{p;a,b}=u_{p;a',b'}e_a$.

Source: derived here. -/
theorem weightedColumnShiftMap_degreeTransport (p a a' b b' : ℤ)
    (hab : a + 2 = b) (hab' : a' + 2 = b') (ha : a = a') (hb : b = b') :
    eqToHom (congrArg (fun n : ℤ => ∏ᶜ weightedFamily K (p + 1) n) ha) ≫
        weightedColumnShiftMap K p a' b' hab' =
      weightedColumnShiftMap K p a b hab ≫
        eqToHom (congrArg (fun n : ℤ => ∏ᶜ weightedFamily K p n) hb) := by
  subst a'
  subst b'
  simp

variable (ε : ∀ w : ℤ, Cochain (K w) (K (w + 1)) (-1)) (p : ℤ)
  (hc : ∀ w : ℤ, δ (-1) 0 (ε w) = 0)
  (hs : ∀ w : ℤ,
    (ε w).comp (ε (w + 1)) (show (-1 : ℤ) + -1 = -2 by omega) = 0)

local notation "NC" q => weightedProductComplex K ε hc hs q

/-- **Actual successor-stage comparison with a two-degree shift.**

Let $C$ be preadditive with countable products and let original closed square-zero mixed
cochains define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Put $T_p(r)=N_{p-r}[2r]$ with transition
$t_{p,r}$, and let $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$ be the original weight-and-shift chart.

The original chart is $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$, induced by $(p+1)-(r+1)=p-r$ and
native shift addition.

Source: derived here. -/
def periodicStageTailIso (r : ℕ) :
    periodicStage K ε (p + 1) hc hs (r + 1) ≅
      (CochainComplex.shiftFunctor C (2 : ℤ)).obj (periodicStage K ε p hc hs r) :=
  (CochainComplex.shiftFunctor C (2 * ((r + 1 : ℕ) : ℤ))).mapIso
      (eqToIso (congrArg (fun q : ℤ => NC q)
        (by omega : (p + 1) - ((r + 1 : ℕ) : ℤ) = p - (r : ℤ)))) ≪≫
    (CochainComplex.shiftFunctorAdd' C (2 * (r : ℤ)) 2
      (2 * ((r + 1 : ℕ) : ℤ)) (by omega)).app (NC (p - (r : ℤ)))

/-- **Actual column transition square for the successor-stage chart.**

Let $C$ be preadditive with countable products and let original closed square-zero mixed
cochains define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Put $T_p(r)=N_{p-r}[2r]$ with transition
$t_{p,r}$, and let $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$ be the original weight-and-shift chart.

The actual transition square is $t_{p,r}[2]e_{p,r}=e_{p,r+1}t_{p+1,r+1}$, with the same original
column insertion on both sides.

Source: derived here. -/
theorem periodicStageTailIso_naturality (r : ℕ) :
    periodicTransition K ε (p + 1) hc hs (r + 1) ≫
        (periodicStageTailIso K ε p hc hs (r + 1)).hom =
      (periodicStageTailIso K ε p hc hs r).hom ≫
        (CochainComplex.shiftFunctor C (2 : ℤ)).map
          (periodicTransition K ε p hc hs r) := by
  apply HomologicalComplex.hom_ext
  intro i
  have hw₀ : (p + 1) - ((r + 1 : ℕ) : ℤ) = p - (r : ℤ) := by omega
  have hw₁ : (p + 1) - ((r + 1 + 1 : ℕ) : ℤ) =
      p - ((r + 1 : ℕ) : ℤ) := by omega
  have ha : i + 2 * ((r + 1 : ℕ) : ℤ) = (i + 2) + 2 * (r : ℤ) := by omega
  have hb : (i + 2 * ((r + 1 : ℕ) : ℤ)) + 2 =
      ((i + 2) + 2 * (r : ℤ)) + 2 := by omega
  have ht := weightedColumnShiftMap_degreeTransport K
    (p - ((r + 1 : ℕ) : ℤ))
    (i + 2 * ((r + 1 : ℕ) : ℤ)) ((i + 2) + 2 * (r : ℤ))
    ((i + 2 * ((r + 1 : ℕ) : ℤ)) + 2)
    (((i + 2) + 2 * (r : ℤ)) + 2) rfl rfl ha hb
  simpa [periodicTransition, periodicStageTailIso, periodicStage, hw₀, hw₁,
    CochainComplex.shiftFunctorAdd', CochainComplex.shiftFunctorObjXIso,
    HomologicalComplex.XIsoOfEq, weightedColumnShiftHom, Category.assoc,
    eqToHom_trans] using ht.symm

/-- **Actual isomorphism between the successor tail and the shifted tower.**

Let $C$ be preadditive with countable products and let original closed square-zero mixed
cochains define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Put $T_p(r)=N_{p-r}[2r]$ with transition
$t_{p,r}$, and let $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$ be the original weight-and-shift chart.
Here $S_2=(-)[2]$ is the native two-degree shift and $u_p:N_{p+1}\to N_p[2]$ is the original
completed column insertion.

The original stage charts give the natural isomorphism $T_{p+1}\circ\sigma\cong S_2\circ T_p$,
where $\sigma(r)=r+1$ is successor indexing.

Source: derived here. -/
def periodicTailShiftIso :
    sequentialSuccessor ⋙ periodicTower K ε (p + 1) hc hs ≅
      periodicTower K ε p hc hs ⋙ CochainComplex.shiftFunctor C (2 : ℤ) := by
  let τ : sequentialSuccessor ⋙ periodicTower K ε (p + 1) hc hs ⟶
      periodicTower K ε p hc hs ⋙ CochainComplex.shiftFunctor C (2 : ℤ) :=
    NatTrans.ofSequence (fun r => (periodicStageTailIso K ε p hc hs r).hom)
      (fun r => by
        simpa only [Functor.comp_map, sequentialSuccessor, periodicTower_map_succ] using
          periodicStageTailIso_naturality K ε p hc hs r)
  exact NatIso.ofComponents (periodicStageTailIso K ε p hc hs)
    (fun f => τ.naturality f)

/-- **Original stage components of the tail–shift isomorphism.**

Let $C$ be preadditive with countable products and let original closed square-zero mixed
cochains define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Put $T_p(r)=N_{p-r}[2r]$ with transition
$t_{p,r}$, and let $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$ be the original weight-and-shift chart.

The component at $r$ of the original tail-to-shift comparison is $e_{p,r}:T_{p+1}(r+1)\to
T_p(r)[2]$.

Source: derived here. -/
@[simp]
theorem periodicTailShiftIso_hom_app (r : ℕ) :
    (periodicTailShiftIso K ε p hc hs).hom.app r =
      (periodicStageTailIso K ε p hc hs r).hom :=
  rfl

/-- **Original column map after the successor-stage chart.**

Let $C$ be preadditive with countable products and let original closed square-zero mixed
cochains define $N_q^n=\prod_{i\ge0}K_{q+i}^{n-2i}$. Put $T_p(r)=N_{p-r}[2r]$ with transition
$t_{p,r}$, and let $e_{p,r}:T_{p+1}(r+1)\cong T_p(r)[2]$ be the original weight-and-shift chart.
Here $S_2=(-)[2]$ is the native two-degree shift and $u_p:N_{p+1}\to N_p[2]$ is the original
completed column insertion.

For the original zero-shift maps $\alpha_q:N_q\to T_q(0)$, the square is
$e_{p,0}t_{p+1,0}\alpha_{p+1}=\alpha_p[2]u_p$.

Source: derived here. -/
theorem periodicInitial_column :
    periodicInitial K ε (p + 1) hc hs ≫ periodicTransition K ε (p + 1) hc hs 0 ≫
        (periodicStageTailIso K ε p hc hs 0).hom =
      weightedColumnShiftHom K ε hc hs p ≫
        (CochainComplex.shiftFunctor C (2 : ℤ)).map (periodicInitial K ε p hc hs) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp [periodicInitial, periodicTransition, periodicStageTailIso, periodicStage,
    CochainComplex.shiftFunctorZero', CochainComplex.shiftFunctorAdd',
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq,
    weightedColumnShiftHom, Category.assoc, eqToHom_trans]

end CochainComplex.NegativeCyclic
