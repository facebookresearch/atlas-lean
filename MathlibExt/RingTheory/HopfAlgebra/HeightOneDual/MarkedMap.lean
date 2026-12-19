/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.HeightOneDual.Readers
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic

/-!
# The marked map to the Cartier dual
-/

@[expose] public noncomputable section
open Polynomial Coalgebra
open scoped TensorProduct
namespace AdjoinRoot.HeightOne
variable (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
attribute [local instance] hopf cocomm
local notation "A" => AdjoinRoot ((X : K[X]) ^ p)
local notation "D" => CartierDual K A
local notation "z" => AdjoinRoot.root ((X : K[X]) ^ p)

private abbrev probe (w : D ⊗[K] D) := TensorProduct.dualDistrib K A A
  (TensorProduct.map (CartierDual.toDual K A).toLinearMap (CartierDual.toDual K A).toLinearMap w)

private lemma probe_primitive (f : D) (a b : A) :
    probe K p (f ⊗ₜ[K] 1 + 1 ⊗ₜ[K] f) (a ⊗ₜ[K] b) =
      f a * (1 : D) b + (1 : D) a * f b := by
  simp only [probe, map_add, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    LinearMap.add_apply, TensorProduct.dualDistrib_apply, CartierDual.toDual_apply]

/-- **The first coefficient functional is primitive in the finite dual.**
In the primitive height-one truncation over a field of characteristic $p$, the coefficient
of $t$ in a product is the sum of the two linear terms times the other constant term. Hence
$d_1$ is primitive for the dual coproduct. The tensor product is ordinary, as for an even
generator or in characteristic two.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the prime-field truncated-polynomial half. This
primitive generator of the dual is derived here, over a field of characteristic $p$. -/
lemma comul_reader : Bialgebra.comulAlgHom K D (reader K p 1) =
    reader K p 1 ⊗ₜ[K] 1 + 1 ⊗ₜ[K] reader K p 1 := by
  let f := reader K p 1
  let l : D ⊗[K] D := Coalgebra.comul (R := K) f
  let r : D ⊗[K] D := f ⊗ₜ[K] 1 + 1 ⊗ₜ[K] f
  have eq : probe K p l = probe K p r := by
    apply ((basis K p).tensorProduct (basis K p)).ext
    rintro ⟨i, j⟩
    rw [Module.Basis.tensorProduct_apply, basis_at, basis_at]
    change probe K p (Coalgebra.comul f) _ = probe K p (f ⊗ₜ[K] 1 + 1 ⊗ₜ[K] f) _
    rw [CartierDual.comul_pairing, probe_primitive, ← pow_add, ← reader_zero]; unfold f
    have hp := (Fact.out : p.Prime).one_lt
    simp only [reader_power, i.isLt, j.isLt, and_true]; split_ifs <;> first | omega | norm_num
  apply CartierDual.tmul_eq_of_pairing_eq; intro a b; exact DFunLike.congr_fun eq _

lemma reader_nil : reader K p 1 ^ p = 0 := by
  rw [reader_one_pow]; simp [reader]

/-- **The primitive generator maps to the degree-one coefficient reader.**
Evaluation of $t$ at $d_1$ gives a bialgebra map from $K[t]/(t^p)$ to its finite dual when
$K$ has characteristic $p$ and the ordinary primitive coproduct is used. Thus the map respects
both multiplication and comultiplication before its bijectivity is asserted.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 13, printed p. 292, for the truncated-polynomial half. The marking and
extension to fields of characteristic $p$ are derived here, with an even generator or in
characteristic two. -/
@[no_expose] def markedMap : A →ₐc[K] D := by
  let m := evalAt K p (reader K p 1) (reader_nil K p)
  have e : m z = reader K p 1 := AdjoinRoot.liftAlgHom_root ..
  apply BialgHom.ofAlgHom m
  · apply AdjoinRoot.algHom_ext
    change Coalgebra.counit (R := K) (m z) = Bialgebra.counitAlgHom K A z
    rw [e, counit_t, CartierDual.counit_apply, ← pow_zero z, reader_power]; simp
  · apply AdjoinRoot.algHom_ext
    change Algebra.TensorProduct.map m m (Bialgebra.comulAlgHom K A z) =
      Bialgebra.comulAlgHom K D (m z)
    rw [comul_t, e, comul_reader, map_add]; simp only [Algebra.TensorProduct.map_tmul, e, map_one]

lemma markedMap_t : markedMap K p z = reader K p 1 := by
  change evalAt K p (reader K p 1) (reader_nil K p) z = _
  exact AdjoinRoot.liftAlgHom_root ..

lemma marked_power (n : ℕ) : markedMap K p (z ^ n) = (n.factorial : K) • reader K p n := by
  rw [map_pow, markedMap_t, reader_one_pow]

end AdjoinRoot.HeightOne
