/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.HeightOneDual.MarkedMap
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.Data.Nat.Factorial.NatCast
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic

/-!
# Marked self-duality of the primitive height-one truncation
-/

public noncomputable section
open Polynomial Coalgebra
open scoped TensorProduct
namespace AdjoinRoot.HeightOne
variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
attribute [local instance] hopf cocomm
local notation "A" => AdjoinRoot ((X : K[X]) ^ p)
local notation "D" => CartierDual K A
local notation "z" => AdjoinRoot.root ((X : K[X]) ^ p)

lemma factorial_ne (i : Fin p) : (i.val.factorial : K) ≠ 0 :=
  ((IsUnit.natCast_factorial_iff_of_charP p).mpr i.isLt).ne_zero

private def targetBasis : Module.Basis (Fin p) K D :=
  ((basis K p).dualBasis.map (CartierDual.ofDual K A)).unitsSMul
    (fun i => Units.mk0 _ (factorial_ne K p i))

private lemma targetBasis_at (i : Fin p) :
    targetBasis K p i = (i.val.factorial : K) • reader K p i := by
  rw [targetBasis, Module.Basis.unitsSMul_apply, Module.Basis.map_apply, reader,
    dite_eq_left i.isLt]
  have e : (basis K p).dualBasis i = (basis K p).coord i :=
    LinearMap.ext fun x => (basis K p).dualBasis_apply i x
  rw [e]; rfl

private lemma bijective : Function.Bijective (markedMap K p) := by
  let e := (basis K p).equiv (targetBasis K p) (Equiv.refl _)
  have eq : (markedMap K p).toLinearMap = e.toLinearMap := by
    apply (basis K p).ext; intro i
    change markedMap K p (basis K p i) = e (basis K p i)
    rw [Module.Basis.equiv_apply, basis_at, marked_power, targetBasis_at]; rfl
  exact (show ⇑(markedMap K p) = ⇑e from congrArg DFunLike.coe eq) ▸ e.bijective

/-- **The height-one primitive polynomial Hopf algebra is isomorphic to its finite dual.**
Over a field $K$ of prime characteristic $p$, the map from $K[t]/(t^p)$ to its Cartier dual
sending $t$ to the first coefficient reader is a bialgebra isomorphism. The $p$ basis vectors
map to $i!d_i$ for $0\le i<p$, and each of these factorials is a unit. The tensor product is
ordinary (even generator or characteristic two); no exterior-algebra case is asserted.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial half over the prime field.
The marked isomorphism and extension to a field of characteristic $p$ are derived here. -/
def selfDual : A ≃ₐc[K] D := BialgEquiv.ofBijective (markedMap K p) (bijective K p)

lemma selfDual_t : selfDual K p z = reader K p 1 := markedMap_t K p

lemma selfDual_power (i : ℕ) : selfDual K p (z ^ i) = (i.factorial : K) • reader K p i :=
  marked_power K p i

/-- **The self-duality pairs equal monomial degrees with the factorial.**
For $0\le i,j<p$ the marked pairing sends $(t^i,t^j)$ to $i!$ if $i=j$ and zero otherwise.
In particular this is a perfect pairing, not the identification of the algebra with its double
dual. It uses the ordinary primitive coproduct in characteristic $p$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the prime-field truncated-polynomial half, with even
generator or characteristic two. The factorial pairing is derived here. -/
lemma monomial_pair (i j : Fin p) : selfDual K p (z ^ i.val) (z ^ j.val) =
    if i = j then (i.val.factorial : K) else 0 := by
  rw [selfDual_power]; change (i.val.factorial : K) * reader K p i.val (z ^ j.val) = _
  rw [reader_power]; simp [Fin.ext_iff, j.isLt]

/-- **The marked finite-dual isomorphism intertwines the antipodes.**
Under the ordinary primitive Hopf structure on $K[t]/(t^p)$ in characteristic $p$, applying
the antipode before the marked map is the same as applying the finite-dual antipode after it.
In particular this sends the image of the distinguished generator to its negative.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the prime-field truncated-polynomial half. This antipode
check over a field of characteristic $p$ is derived here, with the even-generator or
characteristic-two convention. -/
lemma selfDual_antipode (x : A) : selfDual K p (HopfAlgebra.antipode K x) =
    HopfAlgebra.antipode K (selfDual K p x) := by
  have eq : (selfDual K p).toAlgEquiv.toAlgHom.comp (HopfAlgebra.antipodeAlgHom K A) =
      (HopfAlgebra.antipodeAlgHom K D).comp (selfDual K p).toAlgEquiv.toAlgHom := by
    apply AdjoinRoot.algHom_ext
    change markedMap K p (HopfAlgebra.antipode K z) = HopfAlgebra.antipode K (markedMap K p z)
    rw [antipode_t, map_neg, markedMap_t]
    apply Eq.symm; apply Bialgebra.IsPrimitiveElem.antipode_eq_neg
    exact Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul.mpr
      ((comul_reader K p).trans (add_comm ..))
  exact DFunLike.congr_fun eq x

end AdjoinRoot.HeightOne
