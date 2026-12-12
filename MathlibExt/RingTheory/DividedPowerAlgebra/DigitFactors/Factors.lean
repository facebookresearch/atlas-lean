/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Primitives
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic

/-!
# The individual factors and their primitive coproduct
-/

@[expose] public noncomputable section
open Polynomial DividedPowerAlgebra TensorProduct
open scoped TensorProduct
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]
variable {A : Type*} [CommRing A] [Algebra (F p) A]

abbrev relation : (F p)[X] := X ^ p
abbrev Factor := AdjoinRoot (relation p)
abbrev t := AdjoinRoot.root (relation p)

omit [Fact p.Prime] in
lemma t_nil : t p ^ p = 0 := by
  rw [t, ← AdjoinRoot.mk_X, ← map_pow]; exact AdjoinRoot.mk_self

def factorEval (a : A) (ha : a ^ p = 0) : Factor p →ₐ[F p] A :=
  AdjoinRoot.liftAlgHom (relation p) (Algebra.ofId _ _) a (by simp [relation, ha])

omit [Fact p.Prime] in
lemma eval_t (a : A) (ha) : factorEval p a ha (t p) = a := AdjoinRoot.liftAlgHom_root ..

def leg (i : ℕ) : Factor p →ₐ[F p] D p := factorEval p (gen p i) (gen_nil p i)
lemma leg_t (i : ℕ) : leg p i (t p) = gen p i := eval_t ..

/-- **The prime-power factor maps exhibit the restricted tensor product.** A family of
algebra maps from the individual rings $\mathbf F_p[t]/(t^p)$ into a commutative target
extends uniquely to a map from the rank-one divided power algebra. The leg from the $i$th
factor sends its root to the divided power of index $p^i$. There is no convergence condition
on the family and there are no infinite products of general elements.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287. The marked coproduct
mapping property of the displayed algebra tensor product is derived here. -/
def factorMaps : (D p →ₐ[F p] A) ≃ (ℕ → (Factor p →ₐ[F p] A)) where
  toFun f i := f.comp (leg p i)
  invFun fs := extend p (fun i => fs i (t p)) (fun i => by rw [← map_pow, t_nil, map_zero])
  left_inv f := gen_ext p fun i => by
    change extend p _ _ (c p (p ^ i)) = f (gen p i)
    rw [extend_c, word_radix, Nat.zero_add]; exact congrArg f (leg_t p i)
  right_inv fs := funext fun i => AdjoinRoot.algHom_ext <| by
    change extend p _ _ (leg p i (t p)) = _
    rw [leg_t, gen, extend_c, word_radix, Nat.zero_add]

lemma factorMaps_apply (f : D p →ₐ[F p] A) (i : ℕ) : factorMaps p f i = f.comp (leg p i) := rfl

/-- **Every prime-power divided generator has exact height the characteristic.** Its
$d$th power vanishes exactly for $d\geq p$. In particular no factor variable of the
truncated tensor presentation vanishes early.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287. -/
theorem exact_height (i d : ℕ) : gen p i ^ d = 0 ↔ p ≤ d := by
  refine ⟨fun h => ?_, fun h => pow_eq_zero_of_le h (gen_nil p i)⟩
  by_contra! lt
  have e : gen p i ^ d = (d.factorial : F p) • c p (p^i*d) := by
    simpa [Algebra.smul_def] using gen_pow p i d
  rw [e] at h
  have v := congrArg (read p (p^i*d)) h
  exact fac_ne p lt (by simpa [read_c] using v)

abbrev TSquare := T p ⊗[F p] T p
private def primitiveImage (i : ℕ) : TSquare p := x p i ⊗ₜ 1 + 1 ⊗ₜ x p i
private lemma nil_sum (a b : A) (ha : a ^ p = 0) (hb : b ^ p = 0) : (a + b) ^ p = 0 := by
  have hz : (p : A) = 0 := (map_natCast (algebraMap (F p) A) p).symm.trans
    ((congrArg (algebraMap (F p) A) (ZMod.natCast_self p)).trans (map_zero _))
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) a b
  simpa only [ha, hb, hz, zero_mul, add_zero] using hr

private lemma image_nil (i : ℕ) : primitiveImage p i ^ p = 0 := by
  apply nil_sum p (A := TSquare p)
  · simp [Algebra.TensorProduct.tmul_pow, x_nil]
  · simp [Algebra.TensorProduct.tmul_pow, x_nil]

@[no_expose] def primitiveDiagonal : T p →ₐ[F p] TSquare p :=
  (extend p (primitiveImage p) (image_nil p)).comp (presentation p).toAlgHom

lemma primitiveDiagonal_x (i : ℕ) : primitiveDiagonal p (x p i) =
    x p i ⊗ₜ 1 + 1 ⊗ₜ x p i := by
  change extend p _ _ (presentation p (x p i)) = _
  rw [presentation_x, extend_c, word_radix, Nat.zero_add]; rfl

/-- **The two coproducts are not intertwined by any algebra equivalence.** In the countable
tensor product put the primitive coproduct on every truncated factor. In the divided power
algebra use the coproduct that splits the index. No algebra equivalence commutes with these
maps to the tensor squares, even if it need not preserve the grading or the named generators.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed p. 286, for the Hopf-algebra
distinction. The obstruction in the ungraded setting follows here from the primitive line. -/
theorem no_intertwiner (e : T p ≃ₐ[F p] D p) :
    (diagonal p).comp e.toAlgHom ≠
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom).comp (primitiveDiagonal p) := by
  intro h
  have each (i : ℕ) : IsPrimitive p (e (x p i)) := by
    have z := DFunLike.congr_fun h (x p i)
    simpa [IsPrimitive, AlgHom.comp_apply, primitiveDiagonal_x] using z
  exact no_primitive_equiv p e ⟨each 0, each 1⟩

end DividedPowerDigits
