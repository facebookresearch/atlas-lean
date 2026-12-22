/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CohomologyOperations.ProjectiveProduct.NormalForm
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.ZMod
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Tactic.Ring

/-!
# The integral presentation for the product Bockstein calculation

The two inner variables represent degree-two classes and the outer variable a degree-three
class. The proof identifies the full ideal of relations, not only four relations which vanish.
-/

public noncomputable section

namespace ProjectiveProduct

abbrev Base := MvPolynomial Bool ℤ
abbrev Words := Polynomial Base
abbrev U : Base := MvPolynomial.X false
abbrev V : Base := MvPolynomial.X true
abbrev L : Words := Polynomial.C U
abbrev M : Words := Polynomial.C V
abbrev N : Words := Polynomial.X
abbrev cubic : Base := U ^ 2 * V + U * V ^ 2
abbrev quad : Words := N ^ 2 + Polynomial.C cubic

abbrev reduce : Base →+* P := MvPolynomial.map (Int.castRingHom K)
abbrev aug : Base →+* ℤ := MvPolynomial.constantCoeff
private abbrev coeffs : Base →+* ℤ × P := aug.prod ((frobenius P 2).comp reduce)

private def readWord : Words →+* ℤ × P := Polynomial.eval₂RingHom coeffs (0, mixed)

private lemma read_C (a : Base) : readWord (Polynomial.C a) = (aug a, (reduce a) ^ 2) :=
  Polynomial.eval₂_C ..
private lemma read_X : readWord N = (0, mixed) := Polynomial.eval₂_X ..

private lemma coeff_ok (a : Base) : (aug a, (reduce a) ^ 2) ∈ integral := by
  rw [mem_integral]; constructor
  · rw [map_pow, MvPolynomial.constantCoeff_map]; change _ = ((aug a : K) ^ 2)
    have h (k : K) : k ^ 2 = k := by decide +revert
    rw [h]
  · exact (closed_iff _).mpr ⟨reduce a, 0, by simp⟩

private lemma mixed_ok : ((0 : ℤ), mixed) ∈ integral := by
  rw [mem_integral]; exact ⟨by simp [mixed, x, y], beta_mixed⟩

private lemma lands (f : Words) : readWord f ∈ integral := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact integral.add_mem hf hg
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, read_C, read_X]
    exact integral.mul_mem (coeff_ok a) (integral.pow_mem mixed_ok n)

def evaluate : Words →+* integral := readWord.codRestrict integral lands

lemma evaluate_linear (a b : Base) :
    (evaluate (Polynomial.C a + Polynomial.C b * N)).val =
      (aug a, reduce a ^ 2 + mixed * reduce b ^ 2) := by
  change readWord _ = _; rw [map_add, map_mul, read_C, read_C, read_X]; apply Prod.ext
  · change aug a + aug b * 0 = _; ring
  · change _ + _ * mixed = _; ring

lemma linear_representative (v : integral) :
    ∃ a b : Base, evaluate (Polynomial.C a + Polynomial.C b * N) = v := by
  obtain ⟨⟨z, f⟩, hf⟩ := v
  obtain ⟨hc, hclosed⟩ := (mem_integral z f).mp hf
  obtain ⟨a, b, rfl⟩ := (closed_iff f).mp hclosed
  have hr := MvPolynomial.map_surjective (σ := Bool) (Int.castRingHom K) (ZMod.intCast_surjective)
  obtain ⟨A, hA⟩ := hr a; obtain ⟨B, hB⟩ := hr b
  have hz : (z : K) = MvPolynomial.constantCoeff a := by
    have h (k : K) : k ^ 2 = k := by decide +revert
    simpa [mixed, x, y, h] using hc
  let A' := A - MvPolynomial.C (aug A) + MvPolynomial.C z
  have hrA : reduce A' = a := by
    have e := MvPolynomial.constantCoeff_map (Int.castRingHom K) A
    rw [hA] at e
    simp only [A', map_add, map_sub, MvPolynomial.map_C, hA]
    change a - MvPolynomial.C ((Int.castRingHom K) (aug A)) + MvPolynomial.C (z : K) = a
    rw [← e, hz]; abel
  refine ⟨A', B, Subtype.ext ?_⟩
  rw [evaluate_linear, hrA, hB]; simp [A']

lemma evaluate_surjective : Function.Surjective evaluate := fun v => by
  obtain ⟨a, b, h⟩ := linear_representative v; exact ⟨Polynomial.C a + Polynomial.C b * N, h⟩

/-- **The four relations on the integral projective-product generators.** Over the integers,
take variables $L,M$ of degree two and $N$ of degree three. The relation ideal is generated
by $2L,2M,2N$ and $N^2+L^2M+LM^2$. It does not contain the integer two itself.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the integral
cohomology presentation. Here the ideal is in the polynomial coordinates of the calculation. -/
def relations : Ideal Words := Ideal.span {2 * L, 2 * M, 2 * N, quad}

private lemma cubic_red : reduce cubic = mixed := by simp [cubic, mixed, U, V, x, y]

private lemma relations_le : relations ≤ RingHom.ker evaluate := by
  apply Ideal.span_le.mpr; intro r h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals apply RingHom.mem_ker.mpr; apply Subtype.ext; change readWord _ = 0
  · rw [map_mul, map_ofNat, read_C]; apply Prod.ext
    · change 2 * aug U = 0; simp [aug, U]
    · change (2 : P) * _ = 0; rw [CharTwo.two_eq_zero (R := P), zero_mul]
  · rw [map_mul, map_ofNat, read_C]; apply Prod.ext
    · change 2 * aug V = 0; simp [aug, V]
    · change (2 : P) * _ = 0; rw [CharTwo.two_eq_zero (R := P), zero_mul]
  · rw [map_mul, map_ofNat, read_X]; apply Prod.ext
    · change (2 : ℤ) * 0 = 0; ring
    · change (2 : P) * _ = 0; rw [CharTwo.two_eq_zero (R := P), zero_mul]
  · change readWord (N ^ 2 + Polynomial.C cubic) = _
    rw [map_add, map_pow, read_X, read_C]; apply Prod.ext
    · change (0 : ℤ) ^ 2 + aug cubic = 0; simp [aug, cubic, U, V]
    · change mixed ^ 2 + reduce cubic ^ 2 = 0; rw [cubic_red, CharTwo.add_self_eq_zero]

lemma reduce_eq_zero (a : Base) : reduce a = 0 ↔ 2 ∣ a := by
  refine ⟨fun h => ?_, ?_⟩
  · have hk : a ∈ RingHom.ker reduce := h
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton] at hk
    exact Ideal.mem_span_singleton.mp (by simpa using hk : a ∈ Ideal.span ({2} : Set Base))
  · rintro ⟨z, rfl⟩; simp [reduce, CharTwo.two_eq_zero (R := P)]

lemma evaluate_linear_zero (a b : Base) :
    evaluate (Polynomial.C a + Polynomial.C b * N) = 0 ↔ aug a = 0 ∧ 2 ∣ a ∧ 2 ∣ b := by
  constructor
  · intro h; have e := congrArg Subtype.val h; rw [evaluate_linear] at e
    obtain ⟨ha, hb⟩ := (normal_zero _ _).mp (congrArg Prod.snd e)
    exact ⟨congrArg Prod.fst e, (reduce_eq_zero a).mp ha, (reduce_eq_zero b).mp hb⟩
  · rintro ⟨ha, ⟨c, rfl⟩, ⟨d, rfl⟩⟩; apply Subtype.ext
    rw [evaluate_linear, ha]; simp [reduce, CharTwo.two_eq_zero (R := P)]

private abbrev π := Ideal.Quotient.mk relations
private lemma vanishes {f : Words} (h : f ∈ ({2 * L, 2 * M, 2 * N, quad} : Set Words)) : π f = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span h)

private lemma normal_word (f : Words) :
    ∃ a b : Base, π f = π (Polynomial.C a + Polynomial.C b * N) := by
  have hm : quad.Monic := Polynomial.monic_X_pow_add_C _ (by decide)
  have hq : quad ≠ 1 := by
    intro h; have e := congrArg Polynomial.natDegree h
    rw [Polynomial.natDegree_X_pow_add_C, Polynomial.natDegree_one] at e; contradiction
  have hd := Polynomial.natDegree_modByMonic_lt f hm hq
  rw [Polynomial.natDegree_X_pow_add_C] at hd
  have hr := Polynomial.eq_X_add_C_of_natDegree_le_one (show (f %ₘ quad).natDegree ≤ 1 by omega)
  refine ⟨(f %ₘ quad).coeff 0, (f %ₘ quad).coeff 1, ?_⟩
  have he := congrArg π (Polynomial.modByMonic_add_div f quad)
  rw [map_add, map_mul, vanishes (f := quad) (by simp)] at he
  refine Eq.trans (b := π (f %ₘ quad)) ?_ (congrArg π (hr.trans (add_comm ..)))
  exact he.symm.trans (by ring)

private lemma ker_le : RingHom.ker evaluate ≤ relations := by
  intro f hf; apply Ideal.Quotient.eq_zero_iff_mem.mp
  obtain ⟨a, b, h⟩ := normal_word f
  let lift := Ideal.Quotient.lift relations evaluate fun w hw => relations_le hw
  have hz : evaluate (Polynomial.C a + Polynomial.C b * N) = 0 :=
    (congrArg lift h).symm.trans hf
  obtain ⟨h₀, ⟨a', rfl⟩, ⟨b', rfl⟩⟩ := (evaluate_linear_zero a b).mp hz
  have h₀' : aug a' = 0 := by
    rw [map_mul, map_ofNat, mul_eq_zero] at h₀; exact h₀.resolve_left (by decide)
  obtain ⟨u, v, huv⟩ := split_constant a'; rw [h₀', map_zero, zero_add] at huv
  rw [h, huv]
  have eqn : Polynomial.C (2 * (U * u + V * v)) + Polynomial.C (2 * b') * N =
      2 * L * Polynomial.C u + 2 * M * Polynomial.C v + 2 * N * Polynomial.C b' := by
    simp only [map_add, map_ofNat, map_mul, L, M]; ring
  have hL := vanishes (f := 2 * L) (by simp)
  have hM := vanishes (f := 2 * M) (by simp)
  have hN := vanishes (f := 2 * N) (by simp)
  rw [eqn, map_add, map_add, map_mul π (2 * L), map_mul π (2 * M), map_mul π (2 * N), hL, hM, hN]
  ring

/-- **Integral presentation of the two-variable Bockstein coordinate ring.** The quotient of
$\mathbb Z[L,M,N]$ by $(2L,2M,2N,N^2+L^2M+LM^2)$ is isomorphic to the ring of pairs of
an integer and a polynomial Bockstein cycle with matching constants modulo two. Its three
generators reduce to $x^2,y^2,x^2y+xy^2$, respectively. In particular there are no further
relations in these coordinates.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.E, Example 3E.5, printed pp. 306–307, for the presentation of
integral cohomology. The isomorphism here is for the polynomial Bockstein coordinate ring. -/
def presentation : (Words ⧸ relations) ≃+* integral :=
  (Ideal.quotEquivOfEq (le_antisymm relations_le ker_le)).trans
    (RingHom.quotientKerEquivOfSurjective evaluate_surjective)

lemma presentation_mk (f : Words) : presentation (Ideal.Quotient.mk relations f) = evaluate f :=
  by rfl

lemma presentation_L : (presentation (Ideal.Quotient.mk relations L)).val = (0, x ^ 2) := by
  rw [presentation_mk]; change readWord (Polynomial.C U) = _; rw [read_C]; simp [aug, reduce, U, x]

lemma presentation_M : (presentation (Ideal.Quotient.mk relations M)).val = (0, y ^ 2) := by
  rw [presentation_mk]; change readWord (Polynomial.C V) = _; rw [read_C]; simp [aug, reduce, V, y]

lemma presentation_N : (presentation (Ideal.Quotient.mk relations N)).val = (0, mixed) := by
  rw [presentation_mk]; exact read_X

end ProjectiveProduct
