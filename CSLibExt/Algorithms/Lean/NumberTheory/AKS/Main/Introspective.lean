/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Spec
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Introspective exponents

Let $p$ be a prime, $F$ a field containing $\mathbb{Z}/p\mathbb{Z}$, and $r \ge 1$. An exponent
$m$ is *introspective* for a polynomial $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ when
$f(y)^m = f(y^m)$ for every $r$-th root of unity $y \in F$. This is the form, evaluated at the
roots of unity of $F$, of the notion of Agrawal, Kayal and Saxena (Definition 4.4), who ask for
$f(X)^m \equiv f(X^m) \pmod{X^r - 1, p}$; the congruence implies the property here, and the
property here is all the counting argument uses.

Introspective exponents are closed under products (Lemma 4.5), the polynomials for which an
exponent is introspective are closed under products (Lemma 4.6), $p$ is introspective for every
polynomial, and $m / p$ is introspective whenever $m$ is and $p \mid m$ (injectivity of the
Frobenius map of $F$). Every AKS congruence `CongHolds n r a` with $p \mid n$ makes $n$
introspective for $X + a$.

## References

* Manindra Agrawal, Neeraj Kayal, and Nitin Saxena, "PRIMES is in P", *Annals of Mathematics*
  **160** (2004), 781–793, Definition 4.4 and Lemmas 4.5 and 4.6.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.AKS

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F]

/-- **Introspective exponents.** The exponent $m$ is introspective for
$f \in (\mathbb{Z}/p\mathbb{Z})[X]$ with respect to $r$ in the field $F$ when $f(y)^m = f(y^m)$
for every $y \in F$ with $y^r = 1$ (Agrawal, Kayal and Saxena, Definition 4.4, evaluated at the
$r$-th roots of unity of $F$). -/
def Introspective (r m : ℕ) (f : (ZMod p)[X]) : Prop :=
  ∀ y : F, y ^ r = 1 → aeval y f ^ m = aeval (y ^ m) f

variable {F}

/-- **Products of introspective exponents.** If $m$ and $m'$ are introspective for $f$, so is
$m m'$ (Agrawal, Kayal and Saxena, Lemma 4.5). -/
theorem Introspective.mul_exp {r m m' : ℕ} {f : (ZMod p)[X]} (h : Introspective F r m f)
    (h' : Introspective F r m' f) : Introspective F r (m * m') f := by
  intro y hy
  have hym : (y ^ m) ^ r = 1 := by rw [← pow_mul, mul_comm, pow_mul, hy, one_pow]
  rw [pow_mul, h y hy, h' (y ^ m) hym, pow_mul]

/-- **The exponent one is introspective.** The exponent $1$ is introspective for every
polynomial. -/
theorem introspective_one_exp (r : ℕ) (f : (ZMod p)[X]) : Introspective F r 1 f := by
  intro y _
  simp

/-- **Powers of an introspective exponent.** If $m$ is introspective for $f$, so is every power
$m^i$. -/
theorem Introspective.pow {r m : ℕ} {f : (ZMod p)[X]} (h : Introspective F r m f) (i : ℕ) :
    Introspective F r (m ^ i) f := by
  induction i with
  | zero => simpa using introspective_one_exp (F := F) r f
  | succ i ih =>
    rw [pow_succ]
    exact ih.mul_exp h

/-- **Products of polynomials.** If $m$ is introspective for $f$ and for $g$, it is
introspective for $f g$ (Agrawal, Kayal and Saxena, Lemma 4.6). -/
theorem Introspective.mul_poly {r m : ℕ} {f g : (ZMod p)[X]} (hf : Introspective F r m f)
    (hg : Introspective F r m g) : Introspective F r m (f * g) := by
  intro y hy
  rw [map_mul, map_mul, mul_pow, hf y hy, hg y hy]

/-- **The constant polynomial one.** Every exponent is introspective for the polynomial $1$. -/
theorem introspective_one_poly (r m : ℕ) : Introspective F r m (1 : (ZMod p)[X]) := by
  intro y _
  simp

/-- **Finite products of polynomials.** If $m$ is introspective for every $f_i$ with $i \in s$,
it is introspective for $\prod_{i \in s} f_i$ (Agrawal, Kayal and Saxena, Lemma 4.6). -/
theorem introspective_prod {ι : Type*} (s : Finset ι) (f : ι → (ZMod p)[X]) {r m : ℕ}
    (h : ∀ i ∈ s, Introspective F r m (f i)) : Introspective F r m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using introspective_one_poly (F := F) r m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_poly
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **Frobenius on evaluations.** For $f \in (\mathbb{Z}/p\mathbb{Z})[X]$ and $y \in F$,
$f(y)^p = f(y^p)$. -/
theorem aeval_pow_prime_zmod (y : F) (f : (ZMod p)[X]) : aeval y f ^ p = aeval (y ^ p) f := by
  rw [← map_pow, ← ZMod.expand_card, expand_aeval]

/-- **The characteristic is introspective.** The prime $p$ is introspective for every
polynomial over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem introspective_prime (r : ℕ) (f : (ZMod p)[X]) : Introspective F r p f :=
  fun y _ => aeval_pow_prime_zmod y f

/-- **Dividing an introspective exponent by the characteristic.** If $p \mid m$ and $m$ is
introspective for $f$, then so is $m / p$, because the Frobenius map of $F$ is injective. -/
theorem Introspective.div_prime {r m : ℕ} {f : (ZMod p)[X]} (hpm : p ∣ m)
    (h : Introspective F r m f) : Introspective F r (m / p) f := by
  have : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  intro y hy
  obtain ⟨k, rfl⟩ := hpm
  rw [Nat.mul_div_cancel_left k hp.out.pos]
  apply frobenius_inj F p
  simp only [frobenius_def]
  rw [aeval_pow_prime_zmod, ← pow_mul, ← pow_mul, mul_comm k p, h y hy]

/-- **AKS congruences give introspective exponents.** If $p \mid n$ and
$(X + a)^n \equiv X^n + a \pmod{X^r - 1}$ in $(\mathbb{Z}/n\mathbb{Z})[X]$, then $n$ is
introspective for $X + a$ over $\mathbb{Z}/p\mathbb{Z}$ (Agrawal, Kayal and Saxena, §4, the
congruences of step 5 of the algorithm read modulo $p$). -/
theorem introspective_of_congHolds {n r a : ℕ} (hpn : p ∣ n) (h : CongHolds n r a) :
    Introspective F r n (X + C (a : ZMod p)) := by
  intro y hy
  let φ : ZMod n →+* F := (algebraMap (ZMod p) F).comp (ZMod.castHom hpn (ZMod p))
  have key : ∀ g : (ZMod n)[X], eval₂ φ y (g %ₘ (X ^ r - 1)) = eval₂ φ y g := by
    intro g
    rw [modByMonic_eq_sub_mul_div, eval₂_sub, eval₂_mul]
    simp [hy]
  have h2 := congrArg (eval₂ φ y) h
  rw [key, key, eval₂_pow, eval₂_add, eval₂_add, eval₂_X, eval₂_C, eval₂_X_pow] at h2
  simpa [φ] using h2

end Cslib.Algorithms.Lean.AKS
