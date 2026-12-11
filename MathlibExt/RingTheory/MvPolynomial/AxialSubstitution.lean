/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The axial substitution in truncated projective cohomology rings

This is the algebraic obstruction in Hopf's argument, not a construction of a map of
projective spaces or an identification of their singular cohomology rings.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.2,
  proof of Theorem 3.21 and the paragraph following it, p. 223.
  Page numbers here are those of that edition.
-/

public noncomputable section

open MvPolynomial

namespace MvPolynomial.AxialSubstitution

variable (R : Type*) [CommRing R]

/-- **Truncated polynomial ring for two projective factors.**
For a commutative ring $R$ and natural numbers $a,b$, take $R[u,v]/(u^a,v^b)$, the quotient
by the indicated two pure powers. A zero truncation exponent makes this the zero ring.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for equal positive exponents over the field
of two elements. The two-index presentation over $R$ is used here. -/
abbrev ProductRing (a b : ℕ) := MvPolynomial (Fin 2) R ⧸
  Ideal.span ({X 0 ^ a, X 1 ^ b} : Set (MvPolynomial (Fin 2) R))

/-- The residue of coordinate $i$ in the truncated product. -/
abbrev coord (a b : ℕ) (i : Fin 2) : ProductRing R a b := Ideal.Quotient.mk _ (X i)

/-- **Truncated polynomial source of an axial substitution.**
For a commutative ring $R$ and a natural number $n$, the source is the polynomial algebra
on one generator $t$, modulo the single relation $t^n=0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the mod-two source at positive exponent.
The general coefficient ring is used here. -/
abbrev Source (n : ℕ) := AdjoinRoot (Polynomial.X ^ n : Polynomial R)

/-- Its distinguished class of $t$. -/
abbrev gen (n : ℕ) : Source R n := AdjoinRoot.root _

/-- **Coefficient test in a rectangular truncated polynomial ring.**
Let $R$ be a commutative ring with identity and $a,b$ natural numbers. A polynomial represents
zero in $R[u,v]/(u^a,v^b)$ if and only if every coefficient of $u^i v^j$ with $i<a$ and $j<b$
vanishes in $R$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the coefficient test on the binomial
expansion with equal exponents over $\mathbb F_2$. The general polynomial test is derived here. -/
theorem mk_eq_zero_iff {a b : ℕ} (f : MvPolynomial (Fin 2) R) :
    (Ideal.Quotient.mk _ f : ProductRing R a b) = 0 ↔
      ∀ d : Fin 2 →₀ ℕ, d 0 < a → d 1 < b → f.coeff d = 0 := by
  classical
  let S : Set (Fin 2 →₀ ℕ) := {Finsupp.single 0 a, Finsupp.single 1 b}
  have hS : (fun d => monomial d (1 : R)) '' S = {X 0 ^ a, X 1 ^ b} := by
    simp [S, X_pow_eq_monomial]
  rw [Ideal.Quotient.eq_zero_iff_mem, ← hS, mem_ideal_span_monomial_image]
  simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left,
    Finsupp.single_le_iff, mem_support_iff]
  grind

/-- **Binomial criterion for a power of the sum in a truncated product.**
For a commutative ring $R$ with identity, the power $(u+v)^n$ in $R[u,v]/(u^a,v^b)$ vanishes
exactly when $\binom{n}{i}$ vanishes
in $R$ for every $i,j$ with $i+j=n$, $i<a$ and $j<b$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the surviving mixed coefficients over
$\mathbb F_2$ when $a=b=n>0$. The rectangular criterion over $R$ is derived here. -/
theorem sum_pow_eq_zero_iff (a b n : ℕ) :
    (coord R a b 0 + coord R a b 1) ^ n = 0 ↔
      ∀ i j : ℕ, i + j = n → i < a → j < b → (n.choose i : R) = 0 := by
  change ((Ideal.Quotient.mk _) (X 0) + (Ideal.Quotient.mk _) (X 1)) ^ n = 0 ↔ _
  rw [← map_add, ← map_pow, mk_eq_zero_iff]
  simp only [coeff_add_pow, Finset.mem_antidiagonal]
  constructor
  · intro h i j hij hi hj
    let d : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j
    have h0 : d 0 = i := by simp [d]
    have h1 : d 1 = j := by simp [d]
    simpa [h0, h1, hij] using h d (h0 ▸ hi) (h1 ▸ hj)
  · intro h d h0 h1; split_ifs with hd
    · exact h _ _ hd h0 h1
    · exact Nat.cast_zero

/-- **Existence and uniqueness of substitution by the sum of the two generators.**
Let $R$ be a commutative ring with identity. There is a unique $R$-algebra map from
$R[t]/(t^n)$ to $R[u,v]/(u^a,v^b)$ taking $t$ to
$u+v$ if and only if each surviving binomial coefficient of degree $n$ is zero in $R$:
$\binom{n}{i}=0$ whenever $i+j=n$, $i<a$ and $j<b$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the substitution forced on the mod-two
cohomology rings and the necessary binomial vanishing. Sufficiency, uniqueness and the
rectangular form over a general coefficient ring are derived here. -/
theorem existsUnique_substitution_iff (a b n : ℕ) :
    (∃! f : Source R n →ₐ[R] ProductRing R a b, f (gen R n) = coord R a b 0 + coord R a b 1) ↔
      ∀ i j : ℕ, i + j = n → i < a → j < b → (n.choose i : R) = 0 := by
  rw [← sum_pow_eq_zero_iff]
  let P := (Polynomial.X ^ n : Polynomial R)
  let u := coord R a b 0 + coord R a b 1
  constructor
  · rintro ⟨f, hf, _⟩
    have h := AdjoinRoot.aeval_algHom_eq_zero P f
    simpa only [P, map_pow, Polynomial.aeval_X, ← hf, gen] using h
  · intro hu
    let i := Algebra.ofId R (ProductRing R a b)
    have H : P.eval₂ i u = 0 := by
      simpa only [P, Polynomial.eval₂_pow, Polynomial.eval₂_X] using hu
    refine ⟨AdjoinRoot.liftAlgHom P i u H, AdjoinRoot.liftAlgHom_root .., ?_⟩
    intro g hg; exact AdjoinRoot.algHom_ext (hg.trans (AdjoinRoot.liftAlgHom_root ..).symm)

@[simp] theorem gen_pow (n : ℕ) : gen R n ^ n = 0 := by
  change AdjoinRoot.mk _ Polynomial.X ^ n = 0
  rw [← map_pow]; exact AdjoinRoot.mk_self

/-- **Coordinate restrictions in the truncated product presentation.**
For a commutative ring $R$ with identity and $n>0$, restriction to either axis is the
$R$-algebra map from $R[u,v]/(u^n,v^n)$ to
$R[t]/(t^n)$ taking the chosen variable to $t$ and the other to zero.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the maps in the mod-two cohomology
presentation. Their construction over an arbitrary commutative ring is derived here. -/
def axis (n : ℕ) (hn : 0 < n) (j : Fin 2) : ProductRing R n n →ₐ[R] Source R n :=
  let φ := MvPolynomial.aeval (fun i : Fin 2 => if i = j then gen R n else 0)
  Ideal.Quotient.liftₐ _ φ (by
    intro f hf
    apply (show Ideal.span ({X 0 ^ n, X 1 ^ n} : Set (MvPolynomial (Fin 2) R)) ≤
      RingHom.ker φ.toRingHom from Ideal.span_le.mpr (by
        rintro t (rfl | h)
        · change φ (X 0 ^ n) = 0
          rw [map_pow, MvPolynomial.aeval_X]; split <;> simp [hn.ne']
        · obtain rfl : t = X 1 ^ n := h
          change φ (X 1 ^ n) = 0
          rw [map_pow, MvPolynomial.aeval_X]; split <;> simp [hn.ne'])) hf)

@[simp] theorem axis_coord {n : ℕ} (hn : 0 < n) (j i : Fin 2) :
    axis R n hn j (coord R n n i) = if i = j then gen R n else 0 := by
  exact MvPolynomial.aeval_X (fun k : Fin 2 => if k = j then gen R n else 0) i

private lemma coord_pow (n : ℕ) (j : Fin 2) : coord R n n j ^ n = 0 := by
  change (Ideal.Quotient.mk _ (X j) : ProductRing R n n) ^ n = 0
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  apply Ideal.subset_span
  fin_cases j <;> simp

private def includeAxis (n : ℕ) (j : Fin 2) : Source R n →ₐ[R] ProductRing R n n :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId R _) (coord R n n j) (by
    simpa only [Polynomial.eval₂_pow, Polynomial.eval₂_X] using coord_pow R n j)

private lemma includeAxis_gen (n : ℕ) (j : Fin 2) :
    includeAxis R n j (gen R n) = coord R n n j := AdjoinRoot.liftAlgHom_root ..

/-- **Axis restrictions detect the normalized linear image.**
Let $R$ be a commutative ring with identity, $n>0$, and $z$ a linear combination over $R$
of the two coordinate generators of
$R[u,v]/(u^n,v^n)$. Both restrictions of $z$ equal the generator of $R[t]/(t^n)$ if and
only if $z=u+v$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for determining the two degree-one
coefficients by restriction over the field of two elements. The form over $R$ is derived here. -/
theorem axes_iff_eq_sum {n : ℕ} (hn : 0 < n) (z : ProductRing R n n)
    (hz : ∃ r s : R, z = r • coord R n n 0 + s • coord R n n 1) :
    (∀ j, axis R n hn j z = gen R n) ↔ z = coord R n n 0 + coord R n n 1 := by
  obtain ⟨r, s, rfl⟩ := hz
  constructor
  · intro h
    have hr : r • gen R n = gen R n := by simpa using h 0
    have hs : s • gen R n = gen R n := by simpa using h 1
    simpa only [map_smul, includeAxis_gen] using congrArg₂ (· + ·)
      (congrArg (includeAxis R n 0) hr) (congrArg (includeAxis R n 1) hs)
  · intro h j; rw [h]; fin_cases j <;> simp

/-- **Prime-power obstruction for the axial substitution in equal dimensions.**
Let $p$ be prime and $n>0$. Over $\mathbb F_p$ a substitution $t\mapsto u+v$ from
$\mathbb F_p[t]/(t^n)$ to $\mathbb F_p[u,v]/(u^n,v^n)$ exists exactly when $n$ is a power
of $p$, including $n=1$. If it exists it is unique.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the characteristic-two power-of-two test.
The formulation for any prime and the converse construction of a ring map are derived here. -/
theorem prime_power_iff (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    (∃! f : Source (ZMod p) n →ₐ[ZMod p] ProductRing (ZMod p) n n,
      f (gen (ZMod p) n) = coord (ZMod p) n n 0 + coord (ZMod p) n n 1) ↔
      ∃ k : ℕ, n = p ^ k := by
  rw [existsUnique_substitution_iff]
  constructor
  · intro h
    refine ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) hn ?_⟩
    intro i hi; rw [Nat.modEq_zero_iff_dvd, ← ZMod.natCast_eq_zero_iff]
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
    exact h i (n - i) (by omega) (by omega) (by omega)
  · rintro ⟨k, rfl⟩ i j hij hi hj
    rw [ZMod.natCast_eq_zero_iff]
    exact (Fact.out : p.Prime).dvd_choose_pow (by omega) hi.ne

/-- **The normalized axial obstruction from the two axis maps.**
Let $p$ be prime and $n>0$. There is an algebra map from $\mathbb F_p[t]/(t^n)$ to
$\mathbb F_p[u,v]/(u^n,v^n)$ which sends $t$ to a linear combination of $u,v$ and restricts
to the identity on both axes if and only if $n$ is a power of $p$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, proof of Theorem 3.21, p. 223, for the mod-two obstruction from the two
factor restrictions. The prime-field criterion, including algebraic sufficiency, is derived here. -/
theorem exists_axis_normalized_iff (p n : ℕ) [Fact p.Prime] (hn : 0 < n) :
    (∃ f : Source (ZMod p) n →ₐ[ZMod p] ProductRing (ZMod p) n n,
      (∃ r s : ZMod p, f (gen (ZMod p) n) = r • coord (ZMod p) n n 0 + s • coord (ZMod p) n n 1) ∧
      ∀ j, (axis (ZMod p) n hn j).comp f = AlgHom.id _ _) ↔ ∃ k : ℕ, n = p ^ k := by
  rw [← prime_power_iff p n hn]
  constructor
  · rintro ⟨f, hlin, haxes⟩
    have h := (axes_iff_eq_sum (ZMod p) hn _ hlin).mp (fun j =>
      DFunLike.congr_fun (haxes j) (gen (ZMod p) n))
    exact ⟨f, h, fun g hg => AdjoinRoot.algHom_ext (hg.trans h.symm)⟩
  · rintro ⟨f, h, _⟩
    refine ⟨f, ⟨1, 1, by simpa only [one_smul] using h⟩, fun j => AdjoinRoot.algHom_ext ?_⟩
    change (axis (ZMod p) n hn j) (f (gen (ZMod p) n)) = gen (ZMod p) n
    rw [h]; fin_cases j <;> simp

/-- **Integral obstruction for the axial substitution in equal dimensions.**
For positive $n$, the substitution $t\mapsto u+v$ from $\mathbb Z[t]/(t^n)$ to
$\mathbb Z[u,v]/(u^n,v^n)$ exists precisely for $n=1$, and is then unique.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, paragraph following Theorem 3.21, p. 223, for the integral binomial argument
in the complex case. The exact existence statement for the ring map is derived here. -/
theorem integral_iff (n : ℕ) (hn : 0 < n) :
    (∃! f : Source ℤ n →ₐ[ℤ] ProductRing ℤ n n,
      f (gen ℤ n) = coord ℤ n n 0 + coord ℤ n n 1) ↔ n = 1 := by
  rw [existsUnique_substitution_iff]
  constructor
  · intro h; by_contra hne
    have h1 := h 1 (n - 1) (by omega) (by omega) (by omega)
    simp [hn.ne'] at h1
  · rintro rfl i j hij hi hj; omega

end MvPolynomial.AxialSubstitution
