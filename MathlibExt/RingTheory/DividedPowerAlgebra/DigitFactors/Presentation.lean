/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DividedPowerAlgebra.DigitFactors.Generators
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

/-!
# The algebra presentation by independent truncated factors
-/

@[expose] public noncomputable section
open DividedPowerAlgebra MvPolynomial
namespace DividedPowerDigits
variable (p : ℕ) [Fact p.Prime]
variable {A B : Type*} [CommRing A] [Algebra (F p) A] [CommRing B] [Algebra (F p) B]

lemma word_radix (z : ℕ → A) (i k : ℕ) : word p z i (p ^ k) = z (i + k) := by
  have hp := (Fact.out : p.Prime).one_lt
  induction k generalizing i with
  | zero => simp only [pow_zero, Nat.add_zero]; rw [word_step]; simp [Nat.mod_eq_of_lt hp,
      Nat.div_eq_of_lt hp, word_zero, digitTerm]
  | succ k ih =>
    rw [word_step, pow_succ, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < p), ih]
    simp [digitTerm, Nat.add_right_comm, Nat.add_assoc, Nat.add_left_comm]

lemma map_word (f : A →ₐ[F p] B) (z : ℕ → A) (i n : ℕ) :
    f (word p z i n) = word p (f ∘ z) i n := by
  by_cases h : n = 0
  · subst n; simp [word_zero]
  rw [word_step p z, word_step p (f ∘ z), map_mul, map_word f z (i+1) (n/p)]
  simp [digitTerm, f.commutes]
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (Fact.out : p.Prime).one_lt

lemma gen_ext {f g : D p →ₐ[F p] A} (h : ∀ i, f (gen p i) = g (gen p i)) : f = g := by
  apply DividedPowerAlgebra.algHom_ext; intro n a
  have e : dp (F p) n a = a ^ n • c p n := by
    simpa [c] using (dp_smul (r := a) (m := (1 : F p)) (n := n))
  have hn : word p (gen p) 0 n = c p n := by simpa using word_gen p 0 n
  rw [e, map_smul, map_smul, ← hn, map_word, map_word]; exact congrArg _ (congrArg
    (fun z : ℕ → A => word p z 0 n) (funext h))

/-- **Maps from the divided power algebra classify sequences with vanishing $p$th powers.**
An algebra map from the rank-one divided power algebra over the prime field is specified by
an arbitrary sequence in its commutative target whose $p$th powers vanish. The sequence is
the image of the divided powers indexed by $1,p,p^2,\ldots$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287, for the tensor product
presentation. Its mapping property for arbitrary commutative targets is derived here. -/
def families : (D p →ₐ[F p] A) ≃ {z : ℕ → A // ∀ i, z i ^ p = 0} where
  toFun f := ⟨fun i => f (gen p i), fun i => by rw [← map_pow, gen_nil, map_zero]⟩
  invFun z := extend p z.val z.property
  left_inv f := gen_ext p fun i => by rw [gen, extend_c, word_radix, Nat.zero_add]
  right_inv z := Subtype.ext <| funext fun i => by
    change extend p z.val z.property (c p (p ^ i)) = _; rw [extend_c, word_radix, Nat.zero_add]

abbrev P := MvPolynomial ℕ (F p)
def powers : Ideal (P p) := Ideal.span (Set.range fun i : ℕ => (X i : P p) ^ p)
abbrev T := P p ⧸ powers p
abbrev mk := Ideal.Quotient.mkₐ (F p) (powers p)
abbrev x (i : ℕ) : T p := mk p (X i)
omit [Fact p.Prime] in
lemma x_nil (i : ℕ) : x p i ^ p = 0 := by
  rw [x, ← map_pow, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

@[no_expose] def assemble : T p →ₐ[F p] D p :=
  Ideal.Quotient.liftₐ (powers p) (aeval (gen p)) <| by
    intro f hf
    suffices powers p ≤ RingHom.ker (aeval (gen p)).toRingHom from this hf
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩; change aeval (gen p) ((X i : P p) ^ p) = 0
    rw [map_pow, aeval_X, gen_nil]

lemma assemble_x (i : ℕ) : assemble p (x p i) = gen p i := by
  change aeval (gen p) (X i : P p) = gen p i; rw [aeval_X]

lemma factor_ext {f g : T p →ₐ[F p] A} (h : ∀ i, f (x p i) = g (x p i)) : f = g :=
  Ideal.Quotient.algHom_ext (F p) (MvPolynomial.algHom_ext h)

/-- **The rank-one divided power algebra is a restricted tensor product over the prime field.**
As an algebra it is the polynomial ring in countably many variables modulo the $p$th powers
of the individual variables: equivalently the tensor product of the height-$p$ one-variable
factors with only finitely many nonunit factors per monomial. The variable at position $i$
corresponds to the divided power of index $p^i$. No formal completion is taken.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.C, Example 3C.5, printed pp. 286–287. -/
def presentation : T p ≃ₐ[F p] D p := AlgEquiv.ofAlgHom (assemble p) (extend p (x p) (x_nil p))
  (gen_ext p fun i => by
    change assemble p (extend p _ _ (c p (p ^ i))) = _
    rw [extend_c, word_radix, Nat.zero_add, assemble_x]; rfl)
  (factor_ext p fun i => by
    change extend p _ _ (assemble p (x p i)) = _
    rw [assemble_x, gen, extend_c, word_radix, Nat.zero_add]; rfl)

lemma presentation_x (i : ℕ) : presentation p (x p i) = c p (p ^ i) := assemble_x p i
lemma presentation_c (n : ℕ) : (presentation p).symm (c p n) = word p (x p) 0 n :=
  extend_c p (x p) (x_nil p) n

end DividedPowerDigits
