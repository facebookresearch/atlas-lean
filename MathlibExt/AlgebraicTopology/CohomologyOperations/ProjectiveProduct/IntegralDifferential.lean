/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CohomologyOperations.ProjectiveProduct.Presentation
public import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-!
# Integral cochains in the four parity classes

In the signed product of the two one-generator models, the even powers form the polynomial
coefficient ring. The odd generators anticommute with each other but need not have square zero.
The direct sum of the degrees is used throughout; there are no infinite cochains in this model.
-/

public noncomputable section

namespace ProjectiveProduct

abbrev Co := QuaternionAlgebra Base U 0 V
abbrev IntegralNormal := QuadraticAlgebra Base cubic 0

@[expose] def half (q : Co) : Co := ⟨U * q.imI + V * q.imJ, -V * q.imK, U * q.imK, 0⟩
@[expose] def differential (q : Co) : Co := 2 • half q
@[expose] def sign (q : Co) : Co := ⟨q.re, -q.imI, -q.imJ, q.imK⟩

private lemma d_components (a b c d : Base) : differential ⟨a, b, c, d⟩ =
    ⟨2 * (U * b + V * c), 2 * (-V * d), 2 * (U * d), 0⟩ := by
  apply QuaternionAlgebra.ext <;> simp [differential, half, two_mul]; ring

/-- **The signed integral product differential.** Write the two odd generators as $i,j$,
with $i^2=U$, $j^2=V$, and $ji=-ij$. Their coboundaries are $2U$ and $2V$. The resulting
differential squares to zero and obeys the signed product rule, with the sign involution
negating precisely the two odd coordinates.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the mod-two product
calculation. The signed integral model is derived here. -/
theorem differential_laws (p q : Co) : differential (differential p) = 0 ∧
    differential (p * q) = differential p * q + sign p * differential q := by
  rcases p with ⟨a, b, c, d⟩; rcases q with ⟨e, f, g, h⟩; constructor <;>
    apply QuaternionAlgebra.ext <;>
    simp [differential, half, sign, QuaternionAlgebra.mk_mul_mk] <;> ring

@[expose] def modTwo (q : Co) : P := parityForm (reduce q.re) (reduce q.imI)
  (reduce q.imJ) (reduce q.imK)

lemma modTwo_surjective : Function.Surjective modTwo := by
  intro f; obtain ⟨a, b, c, d, rfl⟩ := parity_parts f
  have h := MvPolynomial.map_surjective (σ := Bool) (Int.castRingHom K) ZMod.intCast_surjective
  obtain ⟨a, rfl⟩ := h a; obtain ⟨b, rfl⟩ := h b; obtain ⟨c, rfl⟩ := h c; obtain ⟨d, rfl⟩ := h d
  exact ⟨⟨a, b, c, d⟩, rfl⟩

/-- **Reduction of the signed cochain algebra modulo two.** In the four parity coordinates,
reduce coefficients and send $i,j$ to the ordinary polynomial variables $x,y$. This
multiplicative map forgets the integral signs; even powers of the generators map to squares.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the mod-two polynomial
ring. The reduction on the four-coordinate cochain model is derived here. -/
def coefficientReduction : Co →+* P where
  toFun := modTwo
  map_one' := by
    change parityForm (reduce 1) (reduce 0) (reduce 0) (reduce 0) = 1; simp [parityForm]
  map_zero' := by
    change parityForm (reduce 0) (reduce 0) (reduce 0) (reduce 0) = 0; simp [parityForm]
  map_add' a b := by
    simp [modTwo, parityForm, add_pow_char]; ring
  map_mul' u v := by
    rcases u with ⟨a, b, c, d⟩; rcases v with ⟨e, f, g, h⟩
    simp [QuaternionAlgebra.mk_mul_mk, modTwo, parityForm, reduce, U, V, x, y, add_pow_char,
      CharTwo.sub_eq_add]; ring

lemma reduction_exact (q : Co) : modTwo q = 0 ↔ ∃ w : Co, 2 • w = q := by
  rcases q with ⟨a, b, c, d⟩
  rw [modTwo, parityForm_zero, reduce_eq_zero, reduce_eq_zero, reduce_eq_zero, reduce_eq_zero]
  constructor
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, d, rfl⟩
    exact ⟨⟨a, b, c, d⟩, by apply QuaternionAlgebra.ext <;> simp [two_mul]⟩
  · rintro ⟨⟨e, f, g, h⟩, he⟩
    refine ⟨⟨e, ?_⟩, ⟨f, ?_⟩, ⟨g, ?_⟩, ⟨h, ?_⟩⟩
    · simpa [two_mul] using (congrArg QuaternionAlgebra.re he).symm
    · simpa [two_mul] using (congrArg QuaternionAlgebra.imI he).symm
    · simpa [two_mul] using (congrArg QuaternionAlgebra.imJ he).symm
    · simpa [two_mul] using (congrArg QuaternionAlgebra.imK he).symm

/-- **Computing the Bockstein by halving a lifted coboundary.** Lift a mod-two polynomial
to any integral cochain in the signed product model. Its coboundary is twice an integral
cochain, whose reduction is the polynomial Bockstein. This reduction is thus independent
of the lift; it sends $xy$ to $x^2y+xy^2$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the Bockstein product
formula. Its realization by this integral parity model is derived here. -/
theorem half_read (q : Co) : modTwo (half q) = beta (modTwo q) := by
  rw [modTwo, modTwo, beta_form]; rcases q with ⟨a, b, c, d⟩
  simp only [half, map_add, map_mul, map_neg, map_zero, reduce, MvPolynomial.map_X, parityForm,
    CharTwo.neg_eq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, mixed, x, y, U, V]
  ring

def pack : IntegralNormal →+* Co :=
  let w : Co := ⟨0, -V, U, 0⟩
  let root : {z : Co // z * z = cubic • 1 + (0 : Base) • z} := ⟨w, by
    apply QuaternionAlgebra.ext <;> simp [w, QuaternionAlgebra.mk_mul_mk, cubic] <;> ring⟩
  (QuadraticAlgebra.lift root).toRingHom.copy (fun q => ⟨q.re, -V * q.im, U * q.im, 0⟩) (by
    funext q; change _ = q.re • (1 : Co) + q.im • w
    apply QuaternionAlgebra.ext <;> simp [w, smul_eq_mul] <;> ring)

lemma pack_injective : Function.Injective pack := by
  intro a b h; apply QuadraticAlgebra.ext
  · exact congrArg QuaternionAlgebra.re h
  · exact mul_left_cancel₀ (MvPolynomial.X_ne_zero false) (congrArg QuaternionAlgebra.imJ h)

/-- **All integral cocycles in the signed product model.** A closed integral cochain is a
polynomial in $U,V$ plus a polynomial multiple of $Uj-Vi$. This identifies the ring of
actual cocycles before quotienting by boundaries. The mixed generator squares to
$U^2V+UV^2$ because the two cross terms cancel integrally.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the reduced mixed
class. The signed integral cocycle coordinates in this model are derived here. -/
lemma closed_integral (q : Co) : differential q = 0 ↔ q ∈ pack.range := by
  rcases q with ⟨a, b, c, d⟩
  constructor
  · intro h; rw [d_components] at h
    have he : 2 * (U * b + V * c) = 0 := congrArg QuaternionAlgebra.re h
    have hd : 2 * (U * d) = 0 := congrArg QuaternionAlgebra.imJ h
    have h₀ : d = 0 := by simpa [U] using hd
    have h₁ : U * b = -(V * c) := eq_neg_of_add_eq_zero_left (by simpa using he)
    have hc : U ∣ V * c := (dvd_neg.mp (h₁ ▸ dvd_mul_right U b))
    obtain ⟨k, rfl⟩ := ((MvPolynomial.prime_X (R := ℤ) (i := false)).dvd_mul.mp hc).resolve_left
      (by simp [V])
    have hb : b = -V * k := mul_left_cancel₀ (MvPolynomial.X_ne_zero false) (h₁.trans (by ring))
    exact ⟨⟨a, k⟩, by rw [h₀, hb]; rfl⟩
  · rintro ⟨⟨s, k⟩, h⟩; rw [← h]; change differential ⟨s, -V * k, U * k, 0⟩ = 0
    rw [d_components]; apply QuaternionAlgebra.ext <;> simp; ring

private def readCycle (q : IntegralNormal) : integral :=
  evaluate (Polynomial.C q.re + Polynomial.C q.im * N)

private lemma read_val (q : IntegralNormal) : (readCycle q).val =
    (aug q.re, reduce q.re ^ 2 + mixed * reduce q.im ^ 2) := evaluate_linear ..

def cycleRead : IntegralNormal →+* integral where
  toFun := readCycle
  map_one' := by
    apply Subtype.ext; rw [read_val]; change (aug 1, reduce 1 ^ 2 + mixed * reduce 0 ^ 2) = 1; simp
  map_zero' := by apply Subtype.ext; rw [read_val]; simp
  map_add' a b := by
    apply Subtype.ext; change (readCycle (a + b)).val = (readCycle a).val + (readCycle b).val
    rw [read_val, read_val, read_val]; apply Prod.ext <;>
      simp [add_pow_char, mul_add]; ring
  map_mul' a b := by
    apply Subtype.ext; change (readCycle (a * b)).val = (readCycle a).val * (readCycle b).val
    rw [read_val, read_val, read_val]; apply Prod.ext <;>
      simp [aug, reduce, cubic, mixed, x, y, U, V, add_pow_char]; ring

lemma cycleRead_apply (a b : Base) : (cycleRead ⟨a, b⟩).val =
    (aug a, reduce a ^ 2 + mixed * reduce b ^ 2) := evaluate_linear ..

lemma pack_reduction (a b : Base) : modTwo (pack ⟨a, b⟩) = (cycleRead ⟨a, b⟩).val.2 := by
  rw [cycleRead_apply]; change parityForm (reduce a) (reduce (-V * b)) (reduce (U * b))
    (reduce 0) = _
  simp [parityForm, reduce, V, U, y, x, mixed, CharTwo.neg_eq]; ring

private lemma read_onto : Function.Surjective cycleRead := fun v => by
  obtain ⟨a, b, h⟩ := linear_representative v; exact ⟨⟨a, b⟩, h⟩

/-- **Boundaries are exactly the integral cycles with zero coordinates in cohomology.**
The signed cocycle $a+(Uj-Vi)b$ is an integral coboundary if and only if its integer
augmentation is zero and both $a,b$ vanish after coefficient reduction modulo two.
The differential is taken on the original four-coordinate cochains, not on the cycle ring.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the integral
cohomology presentation. The boundary criterion on this signed model is derived here. -/
theorem boundary_integral (v : IntegralNormal) :
    (∃ q : Co, differential q = pack v) ↔ cycleRead v = 0 := by
  rcases v with ⟨a, b⟩
  change _ ↔ evaluate (Polynomial.C a + Polynomial.C b * N) = 0
  rw [evaluate_linear_zero]; constructor
  · rintro ⟨⟨c, i, j, k⟩, h⟩; rw [d_components] at h
    have ha : 2 * (U * i + V * j) = a := congrArg QuaternionAlgebra.re h
    have hb : 2 * (U * k) = U * b := congrArg QuaternionAlgebra.imJ h
    have he : U * (2 * k) = U * b := (by ring : U * (2 * k) = 2 * (U * k)).trans hb
    refine ⟨?_, ⟨_, ha.symm⟩, ⟨k, (mul_left_cancel₀ (MvPolynomial.X_ne_zero false) he).symm⟩⟩
    rw [← ha]; simp [aug, U, V]
  · rintro ⟨h, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    have h₀ : aug a = 0 := by
      rw [map_mul, map_ofNat, mul_eq_zero] at h; exact h.resolve_left (by decide)
    obtain ⟨i, j, hij⟩ := split_constant a; rw [h₀, map_zero, zero_add] at hij
    refine ⟨⟨0, i, j, b⟩, ?_⟩; rw [d_components, hij]; apply QuaternionAlgebra.ext <;>
      simp [pack] <;> ring

def boundaries : Ideal IntegralNormal := (RingHom.ker cycleRead).copy
  {v | ∃ q : Co, differential q = pack v} (Set.ext fun v => boundary_integral v)

lemma mem_boundaries (v : IntegralNormal) : v ∈ boundaries ↔ ∃ q : Co, differential q = pack v :=
  Iff.rfl

/-- **Integral cohomology of the signed polynomial model.** Quotienting integral cycles
by the integral coboundaries gives the ring of integer augmentations and mod-two cycles
with matching constants. Equivalently it has the three generators and four relations of
the integral presentation. This is a computation on the cochain model.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307. The comparison of the
signed model with the presentation is derived here. -/
def integralCohomology : (IntegralNormal ⧸ boundaries) ≃+* integral :=
  (Ideal.quotEquivOfEq (Ideal.ext fun v => boundary_integral v)).trans
    (RingHom.quotientKerEquivOfSurjective read_onto)

lemma integralCohomology_mk (v : IntegralNormal) :
    integralCohomology (Ideal.Quotient.mk boundaries v) = cycleRead v := by rfl

def cohomologyPresentation : (Words ⧸ relations) ≃+* (IntegralNormal ⧸ boundaries) :=
  presentation.trans integralCohomology.symm

lemma cohomologyPresentation_read (f : Words) :
    integralCohomology (cohomologyPresentation (Ideal.Quotient.mk relations f)) = evaluate f := by
  change integralCohomology (integralCohomology.symm _) = _
  rw [RingEquiv.apply_symm_apply]; exact presentation_mk f

end ProjectiveProduct
