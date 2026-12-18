/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightSlant.Contraction
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Tactic

/-!
# Homological slant and the mixed-pairing sign
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex Preadditive
open scoped TensorProduct MonoidalCategory
namespace ChainComplex.RightSlant
universe u
variable {R : Type u} [CommRing R] (K L : ChainComplex (ModuleCat.{u} R) ℕ)

private def raw (p q : ℕ) : (cochains L).X p ⊗ (tensorObj K L).X (p + q) ⟶ K.X q :=
  ModuleCat.MonoidalCategory.tensorLift
    (fun a z => contractLinear K L q p _ (Nat.add_comm ..) a z)
    (by intro a b z; rw [map_add]; rfl) (by intro r a z; rw [map_smul]; rfl)
    (by intro a z w; exact map_add _ _ _) (by intro r a z; exact map_smul _ _ _)

private lemma raw_tmul (p q : ℕ) (a : (cochains L).X p) (z : (tensorObj K L).X (p + q)) :
    raw K L p q (a ⊗ₜ[R] z) = contract K L q p _ (Nat.add_comm ..) a z := by
  change contractLinear K L q p _ _ a z = _; rw [contractLinear_apply]

private lemma contract_cast (i j n m : ℕ) (e : n = m) (e' : i + j = n)
    (b : (cochains L).X j) (z : (tensorObj K L).X m) :
    contract K L i j n e' b (((tensorObj K L).XIsoOfEq e).inv z) =
    contract K L i j m (e'.trans e) b z := by subst m; rfl

private lemma sign_twice {A : Type*} [AddCommGroup A] (n : ℕ) (z : A) :
    (-1 : ℤ) ^ n • ((-1 : ℤ) ^ n • z) = z := by
  rw [smul_smul, ← mul_pow]; simp

private lemma signed_law {A : Type*} [AddCommGroup A] (p q : ℕ) (u v w : A)
    (h : u = v + (-1 : ℤ) ^ q • w) :
    (-1 : ℤ) ^ (p * (q + 1)) • v = (-1 : ℤ) ^ p •
      ((-1 : ℤ) ^ (p * q) • u - (-1 : ℤ) ^ ((p + 1) * q) • w) := by
  rw [h, Nat.mul_succ, Nat.succ_mul, pow_add, pow_add, smul_add,
    mul_smul, mul_smul, add_sub_cancel_right, smul_comm]

private lemma law (p q : ℕ) :
    ((-1 : ℤ) ^ (p * (q + 1)) • raw K L p (q + 1)) ≫ K.d (q + 1) q = (-1 : ℤ) ^ p •
      (((𝟙 ((cochains L).X p) ⊗ₘ (tensorObj K L).d (p + (q + 1)) (p + q)) ≫
        ((-1 : ℤ) ^ (p * q) • raw K L p q)) -
      (((cochains L).d p (p + 1) ⊗ₘ ((tensorObj K L).XIsoOfEq
        (by omega : (p + 1) + q = p + (q + 1))).inv) ≫
        ((-1 : ℤ) ^ ((p + 1) * q) • raw K L (p + 1) q))) := by
  apply ModuleCat.MonoidalCategory.tensor_ext; intro a z
  change K.d (q + 1) q ((-1 : ℤ) ^ (p * (q + 1)) • raw K L p (q + 1) (a ⊗ₜ[R] z)) =
    (-1 : ℤ) ^ p • (((-1 : ℤ) ^ (p * q) • raw K L p q
      (a ⊗ₜ[R] (tensorObj K L).d (p + (q + 1)) (p + q) z)) -
      (-1 : ℤ) ^ ((p + 1) * q) • raw K L (p + 1) q
        (((cochains L).d p (p + 1) a) ⊗ₜ[R] ((tensorObj K L).XIsoOfEq _).inv z))
  rw [map_zsmul]; simp only [raw_tmul, contract_cast]
  apply signed_law
  exact ConcreteCategory.congr_hom (contract_boundary K L q p _ (Nat.add_comm ..) a) z

/-- **A Koszul sign converts right contraction into a mixed cochain–chain pairing.**
For a degree-$p$ cochain on the second factor and remaining chain degree $q$, multiply right
contraction by $(-1)^{pq}$. The result satisfies the mixed-pairing boundary law and hence
descends by the usual construction on cycles and boundaries in both inputs.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for the unsigned cellular formula. This conversion to the
cochain-first pairing convention is derived here. -/
@[no_expose] def signedPairing : CochainChainGradedPairing (cochains L) (tensorObj K L) K where
  pair p q := (-1 : ℤ) ^ (p * q) • raw K L p q
  boundary := law K L

/-- **A class in tensor-product homology can be slanted by a class on the second factor.**
Given a cohomology class in degree $p$ on $L$ and a homology class in degree $p+q$ on
$K\otimes L$, evaluate the right factor to obtain a homology class in degree $q$ on $K$.
This is bilinear and independent of the representatives in both arguments. The sign used for
the auxiliary mixed pairing is removed, so the cell formula is $a(y)x$ on $x\otimes y$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 5, printed p. 280, for cellular chains. The tensor-complex form is derived here. -/
def homological (p q : ℕ) : (cochains L).homology p ⊗ (tensorObj K L).homology (p + q) ⟶
    K.homology q := (-1 : ℤ) ^ (p * q) • (signedPairing K L).pairHomology p q

-- Keep a representative in the actual cycle module, not a noncanonical section of homologyπ.
def cycleValue (p q : ℕ) (a : (cochains L).cycles p) (z : (tensorObj K L).cycles (p + q)) :
    K.cycles q := (-1 : ℤ) ^ (p * q) • (signedPairing K L).pairCycles p q (a ⊗ₜ[R] z)

lemma cycleValue_read (p q : ℕ) (a : (cochains L).cycles p) (z : (tensorObj K L).cycles (p + q)) :
    K.iCycles q (cycleValue K L p q a z) = contract K L q p _ (Nat.add_comm ..)
      ((cochains L).iCycles p a) ((tensorObj K L).iCycles (p + q) z) := by
  have h := ConcreteCategory.congr_hom ((signedPairing K L).pairCycles_i p q) (a ⊗ₜ[R] z)
  change K.iCycles q _ = (-1 : ℤ) ^ (p * q) • raw K L p q
    (((cochains L).iCycles p a) ⊗ₜ[R] ((tensorObj K L).iCycles (p + q) z)) at h
  rw [cycleValue, map_zsmul]
  exact (congrArg ((-1 : ℤ) ^ (p * q) • ·) h).trans ((sign_twice _ _).trans (raw_tmul ..))

lemma homological_read (p q : ℕ) (a : (cochains L).cycles p) (z : (tensorObj K L).cycles (p + q)) :
    homological K L p q (((cochains L).homologyπ p a) ⊗ₜ[R] ((tensorObj K L).homologyπ (p + q) z)) =
      K.homologyπ q (cycleValue K L p q a z) := by
  have h := ConcreteCategory.congr_hom ((signedPairing K L).tensor_homologyπ_comp_pairHomology p q)
    (a ⊗ₜ[R] z)
  rw [cycleValue, map_zsmul]; exact congrArg ((-1 : ℤ) ^ (p * q) • ·) h

end ChainComplex.RightSlant
