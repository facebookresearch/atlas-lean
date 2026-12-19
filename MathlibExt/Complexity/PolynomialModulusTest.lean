/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-!
# Testing formal identities by polynomial moduli

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1)–(2), pp. 41–42. The exercise asks for a randomized efficient test from random
polynomial moduli. The finite reduction and degree-weighted bounds here are for the specified
modulus families, not an identification of uniform irreducibles with all random polynomials or a
machine-time claim.
-/

open Finset Polynomial

namespace MathlibExt.PolynomialModulusTest

/-- **Arithmetic formulas with power gates.** Leaves are elements of $F$ or variable names
in $I$. Internal gates use addition, multiplication, and a natural exponent, not a list of
repeated factors. This syntax does not count the runtime of field operations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5, p. 42, specifies finite-field formulas with binary exponents. Here the syntax
stores each exponent as a natural number. -/
public inductive Expr (F I : Type*) where
  | const (a : F) | var (i : I) | add (f g : Expr F I)
  | mul (f g : Expr F I) | pow (f : Expr F I) (e : ℕ)
  deriving DecidableEq

variable {F I : Type*} {n : ℕ}

/-- **Evaluate the formula in a target semiring.** Map coefficients of type $F$ and named
variables in $I$ to a semiring $R$, then perform each indicated operation in $R$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5, p. 42, describes field formulas. This generic evaluator also gives their
formal polynomial interpretation. -/
@[expose] public def Expr.eval {R : Type*} [Semiring R] (c : F → R) (v : I → R) : Expr F I → R
  | .const a => c a | .var i => v i | .add f g => f.eval c v + g.eval c v
  | .mul f g => f.eval c v * g.eval c v | .pow f e => f.eval c v ^ e

/-- **Syntactic total-degree budget.** A variable costs one, a constant zero, products add
budgets, sums take their maximum, and exponentiation multiplies by the given exponent.
Cancellation is allowed, so this need not be the actual degree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(2), p. 42, asks to reduce formulas to one variable. By `budget_ok` the
budget bounds the total degree of the formal polynomial, so it supplies a radix without
expanding the input formula. -/
@[expose] public def Expr.budget : Expr F I → ℕ
  | .const _ => 0 | .var _ => 1 | .add f g => max f.budget g.budget
  | .mul f g => f.budget + g.budget | .pow f e => e * f.budget

/-- **Kronecker substitution on syntax.** For $n$ variables indexed from zero, send variable
$i$ to $X^{B^i}$. The output has one variable and retains all original internal gates.
The map computes exponents but never expands a power into a string of multiplications.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(2), p. 42, asks for a deterministic reduction. Here the reduction is an
explicit syntax map; `reduction` proves that it preserves nonzeroness and bounds the degree. -/
@[expose] public def Expr.pack (B : ℕ) : Expr F (Fin n) → Expr F Unit
  | .const a => .const a | .var i => .pow (.var ()) (B ^ i.val)
  | .add f g => .add (f.pack B) (g.pack B) | .mul f g => .mul (f.pack B) (g.pack B)
  | .pow f e => .pow (f.pack B) e

variable [Field F]

private noncomputable abbrev formal (f : Expr F (Fin n)) := f.eval MvPolynomial.C MvPolynomial.X
private noncomputable abbrev uni (f : Expr F Unit) : F[X] := f.eval C (fun _ ↦ X)
private noncomputable abbrev substHom (F : Type*) [Field F] (n B : ℕ) :=
  MvPolynomial.eval₂Hom (Polynomial.C : F →+* F[X]) (fun i : Fin n ↦ X ^ B ^ i.val)

private theorem subst_eq (f : Expr F (Fin n)) (B : ℕ) :
    substHom F n B (formal f) = uni (f.pack B) := by
  induction f <;> simp_all [substHom, formal, uni, Expr.eval, Expr.pack]

/-- **The budget bounds the formal degree.** For any field $F$ and formula $f$ in $n$
variables, the total degree of the formal polynomial of $f$ (its evaluation in
`MvPolynomial (Fin n) F`) is at most `f.budget`.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §2.5,
Problem 2.5(2), p. 42, asks to reduce formulas to one variable. This degree bound for the
syntactic budget is derived here. -/
public theorem budget_ok (f : Expr F (Fin n)) :
    (f.eval MvPolynomial.C MvPolynomial.X).totalDegree ≤ f.budget := by
  induction f with
  | const a => simp [Expr.eval, Expr.budget]
  | var i => simp [Expr.eval, Expr.budget]
  | add f g hf hg => exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max hf hg)
  | mul f g hf hg => exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hf hg)
  | pow f e hf => exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hf)

private def index (B : ℕ) (v : Fin n → ℕ) := ∑ i, B ^ i.val * v i

private theorem index_digits (B : ℕ) (v : Fin n → ℕ) :
    index B v = Nat.ofDigits B (List.ofFn v) := by
  induction n with
  | zero => simp [index]
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ← ih]
    simp [index, Fin.sum_univ_succ, pow_succ, mul_left_comm, mul_assoc, mul_sum]

private theorem bounded_index {B : ℕ} (hb : 1 < B) (v : Fin n → ℕ) (h : ∀ i, v i < B) :
    index B v < B ^ n := by
  rw [index_digits]; simpa using Nat.ofDigits_lt_base_pow_length hb (l := List.ofFn v) (by simpa)

private theorem index_inj {B : ℕ} (hb : 1 < B) {v w : Fin n → ℕ} (hv : ∀ i, v i < B)
    (hw : ∀ i, w i < B) (he : index B v = index B w) : v = w := by
  simp only [index_digits] at he
  exact List.ofFn_inj.mp (Nat.ofDigits_inj_of_len_eq hb (by simp) (by simpa) (by simpa) he)

private theorem compressed (P : MvPolynomial (Fin n) F) (B : ℕ) :
    substHom F n B P = ∑ v ∈ P.support, C (P.coeff v) * X ^ index B v := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]; apply sum_congr rfl; intro v _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [← pow_mul, prod_pow_eq_pow_sum, index]

/-- **No cancellation between different bounded exponent vectors.** For a formal polynomial
$P$ over $F$, assume every exponent of every supported monomial is strictly below $B≥2$.
After substituting $X^{B^i}$ for variable $i$, each supported coefficient survives unchanged,
the natural degree is below $B^n$, and the result vanishes exactly when $P=0$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(2), p. 42, asks for a reduction over finite fields. The coefficient and degree
guarantees here also apply over infinite fields. -/
public theorem box (P : MvPolynomial (Fin n) F) {B : ℕ} (hb : 1 < B)
    (hP : ∀ v ∈ P.support, ∀ i, v i < B) :
    let Q := MvPolynomial.eval₂Hom (Polynomial.C : F →+* F[X]) (fun i : Fin n ↦ X ^ B ^ i.val) P
    (∀ v ∈ P.support, Q.coeff (∑ i, B ^ i.val * v i) = P.coeff v) ∧ Q.natDegree < B^n ∧
      (Q = 0 ↔ P = 0) := by
  intro Q
  have hc (j : ℕ) : Q.coeff j = ∑ v ∈ P.support, if j = index B v then P.coeff v else 0 := by
    rw [show Q = _ from compressed P B, Polynomial.finsetSum_coeff]; simp
  have keep (v) (hv : v ∈ P.support) : Q.coeff (index B v) = P.coeff v := by
    rw [hc, sum_eq_single_of_mem v hv]
    · simp
    · intro w hw hne; apply ite_eq_right; intro he
      exact hne (DFunLike.coe_injective (index_inj hb (hP _ hw) (hP _ hv) he.symm))
  refine ⟨keep, ?_, ?_, fun h ↦ by subst P; exact map_zero _⟩
  · by_contra! h
    have hzero : Q.coeff Q.natDegree = 0 := (hc _).trans (sum_eq_zero fun v hv ↦
      ite_eq_right (by have := bounded_index hb _ (hP v hv); omega))
    have hz : Q = 0 := leadingCoeff_eq_zero.mp (coeff_natDegree.symm.trans hzero)
    rw [hz, natDegree_zero] at h; exact (Nat.not_le_of_gt (pow_pos (by omega : 0 < B) n)) h
  · intro he; ext v
    by_cases hv : v ∈ P.support
    · simpa [he] using (keep v hv).symm
    · simpa using MvPolynomial.notMem_support_iff.mp hv

/-- **The syntax determines a safe radix.** For any field $F$ and formula $f$
in $n$ variables, $B=2+\mathrm{budget}(f)$ works without prior knowledge of cancellations.
The packed formal polynomial has natural degree below $B^n$ and is zero exactly when $f$ is.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(2), p. 42, asks for a deterministic reduction. Here the radix choice and its
explicit degree guarantee are proved for the syntax map. -/
public theorem reduction (f : Expr F (Fin n)) :
    let B := f.budget + 2
    let P := (f.pack B).eval (Polynomial.C : F → F[X]) (fun _ ↦ X)
    P.natDegree < B ^ n ∧ (P = 0 ↔ f.eval MvPolynomial.C MvPolynomial.X = 0) := by
  intro B P
  have h := box (formal f) (B := B) (by dsimp [B]; omega) fun v hv i ↦ by
    have h := ((formal f).degreeOf_le_totalDegree i).trans (budget_ok f)
    exact (MvPolynomial.degreeOf_le_iff.mp h v hv).trans_lt (by dsimp [B]; omega)
  change (uni (f.pack B)).natDegree < _ ∧ (uni (f.pack B) = 0 ↔ formal f = 0)
  rw [← subst_eq]; exact h.2

private noncomputable def binPow (g a : F[X]) (e : ℕ) : F[X] :=
  Nat.binaryRec (1 %ₘ g) (fun b _ r ↦ let s := (r*r) %ₘ g; if b then (s*a) %ₘ g else s) e

private theorem binPow_eq (g a : F[X]) (e : ℕ) : binPow g (a %ₘ g) e = (a ^ e) %ₘ g := by
  induction e using Nat.binaryRec' with
  | zero => simp [binPow]
  | bit b e hb ih =>
    unfold binPow; rw [Nat.binaryRec_eq b e (Or.inr hb)]
    change (let r := binPow g (a %ₘ g) e; let s := (r*r) %ₘ g;
      if b then (s*(a %ₘ g)) %ₘ g else s) = _
    rw [ih]; dsimp only
    rw [← mul_modByMonic (a ^ e) (a ^ e) g]
    cases b <;> simp [Nat.bit_val, two_mul, pow_add, ← mul_modByMonic]

/-- **Gatewise modular evaluator.** For a univariate formula over a field and a monic
modulus $g$, reduce coefficient and variable leaves, add residues, and reduce products.
Power gates square on each binary digit and multiply by the base on a one digit. Polynomial
operations use Mathlib's formal polynomial representation, not a machine-cost model.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1), p. 42, asks about modular testing with binary exponents. This recurrence
keeps the powers in remainder form. -/
public noncomputable def residue (g : F[X]) : Expr F Unit → F[X]
  | .const a => C a %ₘ g | .var _ => X %ₘ g
  | .add f h => residue g f + residue g h | .mul f h => (residue g f * residue g h) %ₘ g
  | .pow f e => binPow g (residue g f) e

/-- **Zero residues are exactly divisibility.** With a monic modulus over any field, the
computed residue is the formal polynomial remainder, and is zero exactly for its multiples.
In particular the zero formula never yields a false nonidentity, even with large exponents.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1), p. 42, asks for a test for formal identities. Here the gate-level
recurrence is related to polynomial division for each monic modulus. -/
public theorem residue_spec (g : F[X]) (hg : g.Monic) (f : Expr F Unit) :
    let P := f.eval (Polynomial.C : F → F[X]) (fun _ ↦ X)
    residue g f = P %ₘ g ∧ (residue g f = 0 ↔ g ∣ P) := by
  intro P
  suffices h : residue g f = uni f %ₘ g from ⟨h, h ▸ modByMonic_eq_zero_iff_dvd hg⟩
  induction f <;> simp_all only [residue, uni, Expr.eval, add_modByMonic,
    ← mul_modByMonic, binPow_eq]

/-- **Weighted count of bad irreducible moduli.** In a finite set $S$ of distinct monic
irreducibles over a field, those giving zero residue on a nonzero formula polynomial $P$
have total degree at most $\deg P$. If all elements of $S$ have degree at least $r$, at most
$\lfloor\deg P/r\rfloor$ are bad for $r>0$. The integer inequality also covers empty pools.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1), pp. 41–42, suggests factorization in the polynomial ring. This bound counts
a supplied pool of monic representatives, not associates. -/
public theorem bad_irreducibles [DecidableEq F] (f : Expr F Unit) (S : Finset F[X]) (r : ℕ)
    (hS : ∀ g ∈ S, g.Monic ∧ Irreducible g ∧ r ≤ g.natDegree)
    (hf : f.eval (Polynomial.C : F → F[X]) (fun _ ↦ X) ≠ 0) :
    let T := S.filter fun g ↦ residue g f = 0
    (∑ g ∈ T, g.natDegree) ≤ (f.eval (Polynomial.C : F → F[X]) (fun _ ↦ X)).natDegree ∧
      r * T.card ≤ (f.eval (Polynomial.C : F → F[X]) (fun _ ↦ X)).natDegree := by
  intro T
  have hT (g) (hg : g ∈ T) := hS g (mem_filter.mp hg).1
  have hprod : (∏ g ∈ T, g) ∣ uni f := prod_dvd_of_coprime (s := id) (by
    intro g hg h hh hne
    exact (hT g hg).2.1.coprime_iff_not_dvd.mpr fun he ↦ hne
      (eq_of_monic_of_associated (hT g hg).1 (hT h hh).1
        ((hT g hg).2.1.associated_of_dvd (hT h hh).2.1 he))) fun g hg ↦
      (residue_spec g (hT g hg).1 f).2.mp (mem_filter.mp hg).2
  have hd := natDegree_le_of_dvd hprod hf
  rw [natDegree_prod _ _ fun g hg ↦ (hT g hg).2.1.ne_zero] at hd
  refine ⟨hd, le_trans ?_ hd⟩
  simpa [mul_comm] using sum_le_sum (fun g hg ↦ (hT g hg).2.2)

/-- **Fixed-degree monic sampling.** Over a field $F$, a seed of $d$ field elements gives
$X^d$ minus the polynomial of degree below $d$ with those coefficients. By `modulus_spec`
the result is monic of degree exactly $d$; it is not an arbitrary polynomial of degree at most
$d$, and it need not be irreducible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1), p. 42, samples a bounded-degree polynomial. Here the leading coefficient is
fixed and only the lower coefficients are sampled. -/
public noncomputable def modulus {d : ℕ} (a : Fin d → F) : F[X] :=
  X ^ d - ((degreeLTEquiv F d).symm a).val

/-- **The sampled modulus is monic of degree $d$.** Over a field $F$, for every seed
$a$ of $d$ field elements, `modulus a` is monic and has natural degree exactly $d$.

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version, §2.5,
Problem 2.5(1), p. 42, samples a bounded-degree polynomial. This property of the fixed-degree
monic sampler is derived here. -/
public theorem modulus_spec {d : ℕ} (a : Fin d → F) :
    (modulus a).Monic ∧ (modulus a).natDegree = d := by
  have h := mem_degreeLT.mp ((degreeLTEquiv F d).symm a).property
  have h' : (-((degreeLTEquiv F d).symm a).val).degree < d := by simpa using h
  refine ⟨by simpa [modulus, sub_eq_add_neg] using monic_X_pow_add h', ?_⟩
  rw [modulus, sub_eq_add_neg, natDegree_eq_of_degree_eq_some]
  rw [degree_add_eq_left_of_degree_lt (by simpa using h'), degree_X_pow]

/-- **Unconditional detection count for the fixed-degree sampler.** For a nonzero formal
univariate polynomial $P$ over a field of order $q$ and $d>0$, at least $(q^d-\deg P)/d$
of the $q^d$ seeds detect it (vacuous if the numerator is negative). In particular, if
$q^d≥2\deg P$, the uniform success probability is at least $1/(2d)$. No irreducibility
test or estimate for the number of monic irreducibles is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1), p. 42, asks about random polynomial moduli. This fixed-degree,
fixed-leading-coefficient bound is obtained by covering extension-field points with root sets,
not by applying the book's count to normalized representatives. -/
public theorem uniform_detection [Fintype F] [DecidableEq F] (P : F[X]) (hP : P ≠ 0)
    (d : ℕ) (hd : 0 < d) :
    let hits := (univ.filter fun a : Fin d → F ↦ P %ₘ modulus a ≠ 0).card
    Fintype.card F ^ d ≤ P.natDegree + hits * d ∧
      (2 * P.natDegree ≤ Fintype.card F ^ d → Fintype.card F ^ d ≤ 2 * d * hits) := by
  classical
  let p := ringChar F
  let : Fact (Nat.Prime p) := ⟨CharP.char_is_prime F p⟩
  let : NeZero d := ⟨hd.ne'⟩
  let K := FiniteField.Extension F p d
  let := Fintype.ofFinite K
  let good := univ.filter fun a : Fin d → F ↦ P %ₘ modulus a ≠ 0
  let roots (g : F[X]) := (g.aroots K).toFinset
  have hr (g : F[X]) : (roots g).card ≤ g.natDegree := by
    apply (Multiset.toFinset_card_le (g.aroots K)).trans
    simpa [Polynomial.aroots] using card_roots' (g.map (algebraMap F K))
  have cover : (univ : Finset K) ⊆ roots P ∪ good.biUnion (fun a ↦ roots (modulus a)) := by
    intro x _; by_cases hx : (aeval x) P = 0
    · exact mem_union_left _ (Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hP,hx⟩))
    let m := minpoly F x
    have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
    have hdeg : m.natDegree ≤ d := (minpoly.natDegree_le (A := F) x).trans_eq
      (FiniteField.finrank_extension F p d)
    let v : degreeLT F d := ⟨(X ^ d : F[X]) %ₘ m, mem_degreeLT.mpr
      ((degree_modByMonic_lt _ hm).trans_le (by
        rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hdeg))⟩
    let a := degreeLTEquiv F d v
    have eqn : modulus a = m * ((X ^ d) /ₘ m) := by
      simp only [modulus, a, LinearEquiv.symm_apply_apply, v]
      linear_combination -(modByMonic_add_div (X ^ d) m)
    have hroot : (aeval x) (modulus a) = 0 := by simp [eqn, m, minpoly.aeval]
    exact mem_union_right _ (mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, fun h ↦ hx
      (aeval_eq_zero_of_dvd_aeval_eq_zero
        ((modByMonic_eq_zero_iff_dvd (modulus_spec a).1).mp h) hroot)⟩,
      Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨(modulus_spec a).1.ne_zero,hroot⟩)⟩)
  have hh := (card_le_card cover).trans (card_union_le _ _)
  have hbi := (card_biUnion_le (s := good) (t := fun a ↦ roots (modulus a))).trans
    (sum_le_sum fun a _ ↦ (hr _).trans_eq (modulus_spec a).2)
  have hq : Fintype.card K = Fintype.card F ^ d := by
    simp only [← Nat.card_eq_fintype_card]; exact FiniteField.natCard_extension F p d
  rw [card_univ, hq] at hh; simp only [sum_const, smul_eq_mul] at hbi
  change _ ≤ P.natDegree + good.card*d ∧ _
  refine ⟨hh.trans (Nat.add_le_add (hr P) hbi), ?_⟩
  intro h; change _ ≤ 2*d*good.card
  nlinarith [hr P]

/-- **One-sided modular test for a multivariate formula.** Over a field of order $q$, put
$B=2+\mathrm{budget}(f)$ for an $n$-variable formula. At any $d>0$ with $q^d≥2B^n$, at
least a $1/(2d)$ fraction of uniform $d$-coefficient seeds have nonzero packed residue if
$f$ is formally nonzero. A zero formula has zero residue for every seed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.5, Problem 2.5(1)–(2), pp. 41–42, asks for polynomial-time tests. Here only the formal
reduction and the finite success guarantee for fixed-degree monic moduli are certified, not a
bit-complexity bound. -/
public theorem test [Fintype F] [DecidableEq F] (f : Expr F (Fin n)) (d : ℕ) (hd : 0 < d)
    (h : 2 * (f.budget + 2) ^ n ≤ Fintype.card F ^ d) :
    let r (a : Fin d → F) := residue (modulus a) (f.pack (f.budget + 2))
    (f.eval MvPolynomial.C MvPolynomial.X = 0 → ∀ a, r a = 0) ∧
    (f.eval MvPolynomial.C MvPolynomial.X ≠ 0 → Fintype.card F ^ d ≤
      2 * d * (univ.filter fun a ↦ r a ≠ 0).card) := by
  intro r; let P := uni (f.pack (f.budget + 2))
  have hr (a : Fin d → F) : r a = P %ₘ modulus a := (residue_spec _ (modulus_spec a).1 _).1
  obtain ⟨hb, he⟩ := reduction f
  constructor
  · intro hz a; rw [hr, show P = 0 from he.mpr hz, zero_modByMonic]
  · intro hn; simp_rw [hr]; exact (uniform_detection P (he.not.mpr hn) d hd).2
      ((Nat.mul_le_mul_left 2 hb.le).trans h)

end MathlibExt.PolynomialModulusTest
