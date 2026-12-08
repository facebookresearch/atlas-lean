/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerProduct
public import MathlibExt.NumberTheory.ModularForms.NewformCoeffAtLevelPrimes
import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.ModularForms.NormalizedEigenform

/-!
# The Fricke sign of a newform of squarefree level

Let `f = ∑ aₙ qⁿ` be a normalized newform of weight `2` on `Γ₀(N)` (`CuspForm.IsGamma0Newform`),
with Fricke sign `ε`: `W_N f = -ε f`. If `N` is squarefree, then `ε = -∏_{p ∣ N} (-a_p)`
(`CuspForm.IsGamma0Newform.fricke_sign_of_squarefree`).

For a set `S` of primes dividing `N`, every Atkin–Lehner datum at `∏_{p ∈ S} p` acts on `f` by
`∏_{p ∈ S} (-a_p)`. This follows by induction on `S`, composing data (`CuspForm.alSlash_alSlash_eq`)
and using `f ∣ W_p = -a_p f` (`CuspForm.IsGamma0Newform.alSlash_eq_neg_smul`). When `S` is the set
of all prime factors, the datum is at `N`, where the slash is the Fricke involution
(`CuspForm.alSlash_eq_fricke`).

`CuspForm.IsGamma0Newform.atkinLehner_properties` collects the four statements of the Atkin–Lehner
theory of weight-two newforms in one conjunction.

## References

* E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ₀(m)*,
  arXiv:1503.02767v1, §5.1, p. 19: for squarefree `N`, the operator `W_p` given by a matrix
  `!![p β, 1; N γ, p]` with `p² β - N γ = p`; and, in the proof of Lemma 5.1, on a primitive form
  `W_p f = λ(p) f` with `λ(p) = ±1` and `U_p f = -λ(p) p^{k-1} f`, in weight `2k`.
* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), §3.3.1(1), p. 6: the statement
  `a_ℓ(f) = -ε(f) ℓ^{(k-2)/2}`.
* W. Stein, *Newforms and Euler Products*, Math 252 lecture notes (11/10/2003), §11.1, p. 96: the
  definition of the Atkin–Lehner operators `W^M_q`; Theorem 11.1.10(1) and (2)(b), p. 96
  (statement only).
* J. E. Cremona, *Algorithms for Modular Elliptic Curves*, 2nd ed., Cambridge University Press,
  1997; online edition (https://johncremona.github.io/book/fulltext/chapter2.pdf), by the page
  numbers printed there: Chapter II, §2.4, p. 19: "The product of all the `W_q` for `q` dividing
  `N` is the Fricke involution `W_N`".
* H. Darmon, *Rational points on modular elliptic curves*, CBMS Regional Conference Series in
  Mathematics 101, American Mathematical Society, 2004; author's version
  (https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf), by the page
  numbers printed there: (2.12), p. 17, the involution `w_N` of `S₂^new(N)`, with the factor
  `-1/(Nτ²)`, and (2.13), p. 18: "for any newform `f` of level `N`, `w_N(f) = ε f`, where
  `ε = ±1`".

Cremona states that `W_N` is the product of the `W_q`, `q ∣ N`; none of these states how
the data at the partial products `∏_{p ∈ S} p` act on `f`, or the sign formula.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm ModularFormClass
open scoped MatrixGroups

namespace CuspForm

namespace IsGamma0Newform

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

omit [NeZero N] in
-- For squarefree `N` and `q ∣ N`, `q` is prime to `N / q`.
private lemma coprime_div_of_squarefree (hN : Squarefree N) {q : ℕ} (hq : q ∣ N) :
    q.Coprime (N / q) := by
  rw [← Nat.mul_div_cancel' hq] at hN
  exact Nat.coprime_of_squarefree_mul hN

-- The slash by an Atkin–Lehner datum is `ℂ`-linear in weight `2`.
private lemma alSlash_smul_of_two {q : ℕ} (W : AtkinLehnerDatum N q) (c : ℂ)
    (F : UpperHalfPlane → ℂ) : alSlash W 2 (c • F) = c • alSlash W 2 F := by
  have hdet : 0 < (W.alGL.det : ℝ) := by
    rw [AtkinLehnerDatum.val_det_alGL]
    exact_mod_cast W.q_pos
  rw [alSlash_def, alSlash_def, ModularForm.smul_slash]
  simp only [UpperHalfPlane.σ, hdet, ↓reduceIte, ContinuousAlgEquiv.refl_apply]

-- For a normalized newform `f` and squarefree `N`, a datum at `∏_{p ∈ S} p`, for primes `p ∣ N`,
-- acts on `f` by `∏_{p ∈ S} (-a_p)`.
private lemma alSlash_eq_prod_neg_qCoeff_smul (hf : IsGamma0Newform f) (hN : Squarefree N)
    (S : Finset ℕ) (hS : S ⊆ N.primeFactors) {q : ℕ} (W : AtkinLehnerDatum N q)
    (hq : q = ∏ p ∈ S, p) : alSlash W 2 ⇑f = (∏ p ∈ S, -qCoeff ⇑f p) • ⇑f := by
  induction S using Finset.induction_on generalizing q with
  | empty =>
    rw [Finset.prod_empty] at hq
    subst hq
    rw [Finset.prod_empty, one_smul, alSlash_eq_self_of_one]
  | insert a S ha ih =>
    have haN : a ∈ N.primeFactors := hS (Finset.mem_insert_self a S)
    have hSN : S ⊆ N.primeFactors := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hpa : a.Prime := Nat.prime_of_mem_primeFactors haN
    have hdvd : (∏ p ∈ S, p) ∣ N := by
      have h := Finset.prod_dvd_prod_of_subset S N.primeFactors (fun p => p) hSN
      rwa [Nat.prod_primeFactors_of_squarefree hN] at h
    obtain ⟨W₁⟩ := AtkinLehnerDatum.nonempty_of_dvd_of_coprime (Nat.dvd_of_mem_primeFactors haN)
      (coprime_div_of_squarefree hN (Nat.dvd_of_mem_primeFactors haN))
    obtain ⟨W₂⟩ := AtkinLehnerDatum.nonempty_of_dvd_of_coprime hdvd
      (coprime_div_of_squarefree hN hdvd)
    rw [Finset.prod_insert ha] at hq
    subst hq
    rw [← alSlash_alSlash_eq W₁ W₂ W f, hf.alSlash_eq_neg_smul hpa W₁, alSlash_smul_of_two,
      ih hSN W₂ rfl, smul_smul, Finset.prod_insert ha]

-- For a normalized newform `f` and squarefree `N`, `W_N f = (∏_{p ∣ N} (-a_p)) f`.
private lemma fricke_eq_prod_neg_qCoeff_smul (hf : IsGamma0Newform f) (hN : Squarefree N) :
    fricke N 2 f = (∏ p ∈ N.primeFactors, -qCoeff ⇑f p) • f := by
  have hNN : N.Coprime (N / N) := by
    rw [Nat.div_self (NeZero.pos N)]
    exact Nat.coprime_one_right N
  obtain ⟨W⟩ := AtkinLehnerDatum.nonempty_of_dvd_of_coprime (dvd_refl N) hNN
  have h := (alSlash_eq_fricke W f).symm.trans (hf.alSlash_eq_prod_neg_qCoeff_smul hN
    N.primeFactors subset_rfl W (Nat.prod_primeFactors_of_squarefree hN).symm)
  ext τ
  simpa using congrFun h τ

/-- **The Fricke sign of a newform of squarefree level.** Let $f=\sum a_nq^n$ be a normalized
newform of weight $2$ and squarefree level $N$, and let $\varepsilon\in\{-1,1\}$ be the sign with
$W_Nf=-\varepsilon f$, where $(W_Nf)(\tau)=N^{-1}\tau^{-2}f(-1/(N\tau))$. Then

$$\varepsilon=-\prod_{p\mid N}(-a_p).$$

Here $f$ is `f : CuspForm (Gamma0 N) 2` with `hf : IsGamma0Newform f`, $W_N$ is the Fricke
involution `fricke N 2`, $a_p$ is `qCoeff ⇑f p`, and the primes dividing $N$ are
`N.primeFactors`.

Source: E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ₀(m)*,
arXiv:1503.02767v1, §5.1, p. 19, for squarefree `N`: the operator `W_p` given by a matrix
`!![p β, 1; N γ, p]` with `p² β - N γ = p`, and, in the proof of Lemma 5.1, `W_p f = λ(p) f` with
`λ(p) = ±1` and `U_p f = -λ(p) p^{k-1} f` for a primitive form `f` of weight `2k` (here `k = 1`,
so `a_p = -λ(p)`).

Source: S. V. Deo and A. Medvedovsky, arXiv:1808.04588v2, §3.3.1(1), p. 6, for
`w_ℓ f = ε(f) f` and `a_ℓ(f) = -ε(f) ℓ^{(k-2)/2}`.

Source: J. E. Cremona, *Algorithms for Modular
Elliptic Curves*, 2nd ed., CUP, 1997, online edition, §2.4, p. 19, for `W_N` on `S₂(Γ₀(N))` as
the product of the `W_q`, `q ∣ N`: "The product of all the `W_q` for `q` dividing `N` is the
Fricke involution `W_N`". The sign formula is derived here. No source cited here states this
step. -/
theorem fricke_sign_of_squarefree (hf : IsGamma0Newform f) (hN : Squarefree N) :
    ∀ ε : ℂ, (ε = 1 ∨ ε = -1) → fricke N 2 f = -ε • f →
      ε = -∏ p ∈ N.primeFactors, -qCoeff ⇑f p := by
  intro ε _ hε
  have h := hε.symm.trans (hf.fricke_eq_prod_neg_qCoeff_smul hN)
  have h1 := congrArg (fun F : CuspForm (Gamma0 N) 2 => qCoeff ⇑F 1) h
  simp only [qCoeff_smul, hf.2.1, mul_one] at h1
  exact neg_eq_iff_eq_neg.1 h1

/-- **Atkin–Lehner theory of weight-two newforms.** Let $f = \sum_{n \ge 1} a_n q^n$ be a
normalized newform of weight $2$ and level $N \ge 1$: a newform of weight $2$ for $\Gamma_0(N)$
that is an eigenfunction of the Hecke operators $T_p$ for $p \nmid N$, with $a_1 = 1$. Then:

1. $U_p f = a_p f$ for every prime $p \mid N$, so that $f$ is a normalized eigenform of weight
   $2$ on $\Gamma_0(N)$;
2. $f$ is an eigenform of the Fricke involution: there is $\varepsilon \in \{-1, 1\}$ with
   $f(-1/(N\tau)) = -\varepsilon N \tau^2 f(\tau)$;
3. for primes $p$: $a_p = 0$ if $p^2 \mid N$, and $a_p \in \{1, -1\}$ if $p \mid N$ and
   $p^2 \nmid N$;
4. if $N$ is squarefree, then $\varepsilon = -\prod_{p \mid N} (-a_p)$.

Here $f$ is `f : CuspForm (Gamma0 N) 2` with `hf : IsGamma0Newform f`, $N \ge 1$ is `[NeZero N]`,
$U_p$ is `heckeULin 2 hpN`, and $a_p$ is `qCoeff ⇑f p`. With
$(W_N f)(\tau) = N^{-1} \tau^{-2} f(-1/(N\tau))$ the Fricke
involution `fricke N 2`, item 2 is `fricke N 2 f = -ε • f`. Items 2 and 4 use the same
$\varepsilon$.

Source: A. O. L. Atkin and J. Lehner, *Hecke operators on `Γ₀(m)`*, Math. Ann. 185 (1970),
134–160, doi:10.1007/BF01359701, at their "weight `k`" `k = 1`, which is weight `2` here
(p. 135), for their newforms `F = x + Σ a(n) xⁿ` (Lemma 18, p. 145, normalized by (4.1),
p. 146), which are, by Lemma 21, p. 146, the forms `CuspForm.IsGamma0Newform` here:
Theorem 3 (i) and (ii), p. 147, `F | T_p = a(p) F` and `F | U_q = a(q) F` for their `T_p` and
`U_q` of (3.1), p. 141, for item 1; (5.4), p. 149, `F(-1/mτ) = γ m^k τ^{2k} F(τ)` with
`γ = ±1`, obtained there "by Theorem 3 and the remark after Lemma 9", for item 2, with
`γ = -ε`; and Theorem 3, p. 147, `a(q) = 0` if `q^α ∥ m` with `α ≥ 2`, and
`a(q) = -q^{k-1} λ(q)` with `λ(q) = ±1` if `α = 1`, for item 3.

Source: W. Stein, *Newforms and Euler
Products*, Math 252 lecture notes (11/10/2003), Theorem 11.1.10, p. 96 (statement only; here
`k = 2` and the character is trivial): part 1, `f ∣ U_q = a_q f` for primes `q` dividing the
level, for item 1, and part 2(b) for item 3.

Source: H. Darmon, *Rational points on modular elliptic
curves*, CBMS 101, AMS, 2004, author's version, (2.13), p. 18, for item 2: "for any newform `f`
of level `N`, `w_N(f) = ε f`, where `ε = ±1`", for the involution `w_N` of (2.12), p. 17, which
carries the factor `-1/(Nτ²)`, so that this `ε` is the `ε` of item 2.

Source: E. M. Baruch and S. Purkait, arXiv:1503.02767v1, §5.1 and the proof of Lemma 5.1, p. 19, for
`W_p f = λ(p) f` and `U_p f = -λ(p) f` in weight `2` for squarefree `N` (item 4).

Source: J. E. Cremona,
*Algorithms for Modular Elliptic Curves*, 2nd ed., CUP, 1997, online edition, §2.4, p. 19, for
`W_N` as the product of the `W_q`, `q ∣ N`. The sign formula of item 4 is derived here. No source
cited here states this step. -/
theorem atkinLehner_properties (hf : IsGamma0Newform f) :
    ((∀ p, p.Prime → ∀ hpN : p ∣ N, heckeULin 2 hpN f = qCoeff ⇑f p • f) ∧
        f.IsNormalizedEigenform) ∧
      ∃ ε : ℂ, ((ε = 1 ∨ ε = -1) ∧ fricke N 2 f = -ε • f) ∧
        ((∀ p, p.Prime → p ^ 2 ∣ N → qCoeff ⇑f p = 0) ∧
          ∀ p, p.Prime → p ∣ N → ¬ p ^ 2 ∣ N → qCoeff ⇑f p = 1 ∨ qCoeff ⇑f p = -1) ∧
        (Squarefree N → ε = -∏ p ∈ N.primeFactors, -qCoeff ⇑f p) := by
  obtain ⟨h1, ε, hε1, hε⟩ := And.intro hf.heckeULin_eigen hf.exists_fricke_eq_neg_smul
  exact ⟨h1, ε, ⟨hε1, hε⟩,
    ⟨fun _ hp h2 => hf.qCoeff_eq_zero_of_prime_of_sq_dvd hp h2,
      fun _ hp hpN h2 => hf.qCoeff_eq_one_or_eq_neg_one_of_prime_of_dvd_of_not_sq_dvd hp hpN h2⟩,
    fun hN => hf.fricke_sign_of_squarefree hN ε hε1 hε⟩

end IsGamma0Newform

end CuspForm

end
