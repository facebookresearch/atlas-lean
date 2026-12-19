/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.HeightOneDual.SelfDual
import Mathlib.Tactic

/-!
# Reading and inverting the factorial pairing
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

lemma read (x : A) (j : Fin p) : selfDual K p x (z ^ j.val) =
    (j.val.factorial : K) * (basis K p).repr x j := by
  let B := (CartierDual.toDual K A).toLinearMap.comp (selfDual K p).toLinearMap
  have e : B.flip (z ^ j.val) = (j.val.factorial : K) • (basis K p).coord j := by
    apply (basis K p).ext; intro i
    change selfDual K p (basis K p i) (z ^ j.val) = (j.val.factorial : K) * (basis K p).repr _ j
    rw [basis_at, monomial_pair, coeff_pow]; split_ifs <;> simp_all [Fin.ext_iff]
  exact DFunLike.congr_fun e x

/-- **The inverse finite-dual map divides the monomial readings by their factorials.**
For a functional $f$ on the ordinary primitive truncation $K[t]/(t^p)$, the coefficient of
$t^i$ in its inverse image under the marked self-duality is $f(t^i)/i!$ for $0\le i<p$.
Consequently the values on the $p$ retained monomials completely and uniquely recover the
polynomial, even in positive characteristic.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the prime-field truncated-polynomial half. This inverse
coefficient formula is derived here for an even generator or in characteristic two. -/
lemma inverse_coeff (f : D) (j : Fin p) : (basis K p).repr ((selfDual K p).symm f) j =
    f (z ^ j.val) / (j.val.factorial : K) := by
  apply (eq_div_iff (factorial_ne K p j)).mpr
  rw [mul_comm, ← read, BialgEquiv.apply_symm_apply]

/-- **The marked Hopf pairing is symmetric on all truncated polynomials.**
For $x=\sum_i x_i t^i$ and $y=\sum_i y_i t^i$ in the ordinary height-one truncation over a
field of characteristic $p$, the pairing is $\sum_{i<p} i! x_i y_i$. Swapping the two inputs
preserves this value, including for nonhomogeneous elements.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial half over the prime field. The
coordinate and symmetry formulas are derived here for an even generator or in
characteristic two. -/
lemma pairing_sum (x y : A) : selfDual K p x y = ∑ i : Fin p,
    (i.val.factorial : K) * (basis K p).repr x i * (basis K p).repr y i := by
  let f := CartierDual.toDual K A (selfDual K p x)
  change f y = _; conv_lhs => rw [← (basis K p).sum_repr y]
  rw [map_sum]; apply Finset.sum_congr rfl; intro i _
  rw [map_smul, basis_at]; change _ * selfDual K p x (z ^ i.val) = _
  rw [read, mul_comm]

lemma pairing_comm (x y : A) : selfDual K p x y = selfDual K p y x := by
  rw [pairing_sum, pairing_sum]; apply Finset.sum_congr rfl; intro i _; ring

/-- **The degree-one marking uniquely determines the map to the dual.**
Any bialgebra map from the ordinary primitive algebra $K[t]/(t^p)$ to its Cartier dual that
sends $t$ to the first coefficient reader equals the marked self-duality map. In particular
there is no independent choice of images for the higher powers of $t$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial half over the prime field.
Uniqueness with this marking is derived here, for an even generator or in characteristic two. -/
lemma unique_marked (f : A →ₐc[K] D) (h : f z = reader K p 1) : f = markedMap K p := by
  have e : f.toAlgHom = (markedMap K p).toAlgHom :=
    AdjoinRoot.algHom_ext (h.trans (markedMap_t K p).symm)
  exact BialgHom.ext fun x => DFunLike.congr_fun e x

local notation "P" => AdjoinRoot ((X : (ZMod p)[X]) ^ p)
local notation "uₚ" => AdjoinRoot.root ((X : (ZMod p)[X]) ^ p)

/-- **The prime-field truncation is its own Cartier dual.**
For every prime $p$, the ordinary primitive Hopf algebra $\mathbb F_p[t]/(t^p)$ admits a
bialgebra isomorphism to its full finite dual that respects the antipode and sends $t^i$ to
$i!$ times its coefficient reader. This is the truncated-polynomial case, not the exterior case.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292 (truncated-polynomial half only). The ordinary tensor
convention is that of Example 3C.3, printed p. 284: even generator or characteristic two. -/
theorem primeField :
    ∃ e : P ≃ₐc[ZMod p] CartierDual (ZMod p) P,
    (∀ n : ℕ, e (uₚ ^ n) = (n.factorial : ZMod p) • reader (ZMod p) p n) ∧
    ∀ x, e (HopfAlgebra.antipode (ZMod p) x) = HopfAlgebra.antipode (ZMod p) (e x) :=
  ⟨selfDual (ZMod p) p, selfDual_power (ZMod p) p, selfDual_antipode (ZMod p) p⟩

end AdjoinRoot.HeightOne
