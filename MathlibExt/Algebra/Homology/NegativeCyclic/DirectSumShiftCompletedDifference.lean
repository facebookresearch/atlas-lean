/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftRoosClass
public import MathlibExt.Algebra.Homology.NegativeCyclic.DirectSumShiftWindowLowerHomology

/-!
# Original completed shift differential and its native Roos sign

Let $k$ be a commutative ring, $V=\mathbb N\to_0k$, and
$s(e_j)=e_{j+1}$. The completed lower and upper coordinate modules are
both $\prod_{N\ge0}V$. In original positive-weight upper coordinates,
the completed mixed differential is
$\partial(x)_N=sx_{N+1}-x_N$.

For the native constant-object inverse tower with bond $s$, the original
Roos difference is $D(x)_N=x_N-sx_{N+1}$. The actual categorical-product
isomorphism therefore sends $D$ to $-\partial$. This comparison is an
explicit equality of the original component maps; no limit, homology, or
cokernel isomorphism is a construction premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CochainComplex.NegativeCyclic

variable (k : Type u) [CommRing k]

/-- **Actual completed lower and upper coordinate module.**

The original completed coordinate module is $W=\prod_{N\ge0}V$.
Lower coordinate $N$ is weight $N$; upper coordinate $N$ is the original
positive weight $N+1$.

Source: derived here. -/
abbrev directSumShiftCompletedCoordinates := ℕ → ℕ →₀ k

/-- **Literal completed mixed differential in the original coordinates.**

The linear map is $\partial(x)_N=sx_{N+1}-x_N$. Its two summands are
the original internal shift at weight $N+1$ and the mixed map $-1$
from weight $N$.

Source: derived here. -/
def directSumShiftCompletedDifferential :
    directSumShiftCompletedCoordinates k →ₗ[k] directSumShiftCompletedCoordinates k where
  toFun x N := directSumCoefficientShift k (x (N + 1)) - x N
  map_add' x y := by
    funext N
    simp only [Pi.add_apply, map_add]
    abel
  map_smul' a x := by
    funext N
    simp only [Pi.smul_apply, map_smul, smul_sub, RingHom.id_apply]

/-- **Actual chosen-product readout for the original shift tower.**

The native module-product isomorphism identifies the chosen categorical
product $P$ of the original shift tower with the completed coordinate
module $W$. It retains every original row projection.

Source: derived here. -/
def directSumShiftCompletedProductIso :
    sequentialProduct (directSumCoefficientTower k) ≅
      ModuleCat.of k (directSumShiftCompletedCoordinates k) :=
  ModuleCat.piIsoPi (fun N : ℕ => (directSumCoefficientTower k).obj (op N))

/-- **Actual original row readout of the completed-product chart.**

For $x\in W$, the inverse product chart has row $x_N$ at every
original tower index $N$.

Source: derived here. -/
theorem directSumShiftCompletedProductIso_inv_π
    (x : directSumShiftCompletedCoordinates k) (N : ℕ) :
    Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N
      ((directSumShiftCompletedProductIso k).inv x) = x N := by
  exact congrArg (fun f => f x)
    (ModuleCat.piIsoPi_inv_kernel_ι
      (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N)

/-- **Actual categorical product projection through the forward chart.**

For $z\in P$, the forward chart has coordinate $\pi_N(z)$.
The equation follows from the original inverse-projection equation and
the native product isomorphism inverse law.

Source: derived here. -/
theorem directSumShiftCompletedProductIso_hom_apply
    (z : sequentialProduct (directSumCoefficientTower k)) (N : ℕ) :
    (directSumShiftCompletedProductIso k).hom z N =
      Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N z := by
  have h := directSumShiftCompletedProductIso_inv_π k
    ((directSumShiftCompletedProductIso k).hom z) N
  rw [(directSumShiftCompletedProductIso k).hom_inv_id_apply] at h
  exact h.symm

/-- **Original sign of the native Roos difference in completed coordinates.**

For every actual chosen-product element $z$ and row $N$, the native
difference reads as $\pi_N(Dz)=\pi_Nz-s\pi_{N+1}z$.
Thus it is the negative of the completed mixed differential.

Source: derived here. -/
theorem directSumShiftCompletedDifference_coordinate
    (z : sequentialProduct (directSumCoefficientTower k)) (N : ℕ) :
    (directSumShiftCompletedProductIso k).hom
        (sequentialDifference (directSumCoefficientTower k) z) N =
      -directSumShiftCompletedDifferential k
        ((directSumShiftCompletedProductIso k).hom z) N := by
  have h := congrArg (fun f => f z)
    (sequentialDifference_π (directSumCoefficientTower k) N)
  change Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N
      (sequentialDifference (directSumCoefficientTower k) z) =
    Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) N z -
      (directSumCoefficientTower k).map (homOfLE (Nat.le_succ N)).op
        (Pi.π (fun N : ℕ => (directSumCoefficientTower k).obj (op N)) (N + 1) z) at h
  rw [directSumCoefficientTower_bond] at h
  rw [directSumShiftCompletedProductIso_hom_apply]
  simp only [directSumShiftCompletedDifferential, directSumShiftCompletedProductIso_hom_apply]
  rw [h]
  abel

/-- **Actual map equality between the native difference and completed differential.**

The original product chart $e:P\simeq W$ satisfies
$e \circ D=-\partial \circ e$. This is an equality of native module morphisms on
all original rows, with the conventional mixed sign preserved.

Source: derived here. -/
theorem directSumShiftCompletedDifference_map :
    sequentialDifference (directSumCoefficientTower k) ≫
        (directSumShiftCompletedProductIso k).hom =
      -((directSumShiftCompletedProductIso k).hom ≫
        ModuleCat.ofHom (directSumShiftCompletedDifferential k)) := by
  ext z N
  exact directSumShiftCompletedDifference_coordinate k z N

/-- **Original completed coefficient vector.**

For $a\in k$, the completed upper vector $y_a$ has coefficient
$ae_0$ in every original positive-weight row. It is the forward readout
of the actual native chosen-product element used in the nonzero Roos class.

Source: derived here. -/
def directSumShiftCompletedCoefficient (a : k) : directSumShiftCompletedCoordinates k :=
  fun _ => Finsupp.single 0 a

/-- **Original coefficient vector read through the actual product chart.**

The native product element $y_a$ reads as the same completed upper
coefficient vector in every row.

Source: derived here. -/
theorem directSumShiftCompletedCoefficient_readout (a : k) :
    (directSumShiftCompletedProductIso k).hom (directSumCoefficientProductElement k a) =
      directSumShiftCompletedCoefficient k a := by
  funext N
  rw [directSumShiftCompletedProductIso_hom_apply, directSumCoefficientProductElement_π]
  rfl

/-- **No completed mixed-differential preimage of a nonzero coefficient vector.**

For $a\ne0$, no $x\in W$ satisfies $\partial x=y_a$. Such an
$x$ would give the forbidden actual difference preimage $-x$ after
transport through the original native product chart.

Source: derived here. -/
theorem directSumShiftCompletedDifferential_no_preimage (a : k) (ha : a ≠ 0) :
    ¬ ∃ x : directSumShiftCompletedCoordinates k,
      directSumShiftCompletedDifferential k x = directSumShiftCompletedCoefficient k a := by
  rintro ⟨x, hx⟩
  apply directSumDifference_no_preimage k a ha
  refine ⟨fun N => -x N, ?_⟩
  intro N
  have h := congrFun hx N
  change directSumCoefficientShift k (x (N + 1)) - x N = Finsupp.single 0 a at h
  simp only [map_neg]
  rw [← h]
  abel

end CochainComplex.NegativeCyclic
