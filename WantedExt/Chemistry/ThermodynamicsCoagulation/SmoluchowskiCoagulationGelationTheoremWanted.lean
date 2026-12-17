/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The Smoluchowski coagulation gelation theorem for homogeneous kernels -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set

/-- **Weak solutions of the discrete Smoluchowski coagulation equation.** For a kernel
$K : \mathbb{N} \times \mathbb{N} \to \mathbb{R}$, a family $c(t) = (c_k(t))_{k \in \mathbb{N}}$,
$t \in \mathbb{R}$, is a weak solution on $[0, \infty)$ of

$$\frac{d c_k}{dt} = \frac12 \sum_{i + j = k} K(i, j)\, c_i c_j - c_k \sum_{j \ge 1} K(k, j)\, c_j
\qquad (k \ge 1)$$

when: each $t \mapsto c_k(t)$ is continuous on $[0, \infty)$; for $t \ge 0$ the index $0$ is
unused ($c_0(t) = 0$), every $c_k(t) \ge 0$, the mass $M_1(t) = \sum_k k\, c_k(t)$ is a convergent
series, and $M_1(t) \le M_1(0)$; for every $k \ge 1$ and $T \ge 0$ the function
$t \mapsto \sum_j K(k, j)\, c_j(t)$ is integrable on $[0, T]$; and for every $k \ge 1$ and $t \ge 0$

$$c_k(t) = c_k(0) + \int_0^t \Bigl(\frac12 \sum_{0 < i < k} K(i, k - i)\, c_i(s)\, c_{k-i}(s) -
  c_k(s) \sum_{j} K(k, j)\, c_j(s)\Bigr)\, ds .$$

An infinite sum of a series that does not converge (unconditionally) is taken to be $0$.

Sources: P. Laurençot, *Weak compactness techniques and coagulation equations*, in *Evolutionary
equations with applications in natural sciences*, Lecture Notes in Mathematics 2126, Springer, 2015,
199–253, https://doi.org/10.1007/978-3-319-11322-7_5, read in the version arXiv:1801.08312v1,
Sec. 1, eqs. (1.1)–(1.2) (the discrete equations) and Sec. 3.2.1, Theorem 3.3, eqs. (3.21)–(3.22)
(the weak form and the mass bound, for the continuous equation); N. Fournier, *On gelation for the
Smoluchowski coagulation equation*, Comptes Rendus. Mathématique 363 (2025), 583–591,
https://doi.org/10.5802/crmath.738, Sec. 2, Definition 1, eqs. (2)–(3), and Lemma 2 (the mass bound
$M_1(t) \le M_1(0)$ for weak solutions). The discrete integrated form, the continuity and
integrability conditions, and the inclusion of the mass bound in the definition are choices of this
definition. -/
def IsSmoluchowskiWeakSolution (K : ℕ → ℕ → ℝ) (c : ℝ → ℕ → ℝ) : Prop :=
  (∀ k, ContinuousOn (fun t => c t k) (Ici 0)) ∧
  (∀ t, 0 ≤ t → c t 0 = 0 ∧ ∀ k, 0 ≤ c t k) ∧
  (∀ t, 0 ≤ t → Summable (fun k : ℕ => (k : ℝ) * c t k) ∧
    ∑' k : ℕ, (k : ℝ) * c t k ≤ ∑' k : ℕ, (k : ℝ) * c 0 k) ∧
  (∀ k, 1 ≤ k → ∀ T, 0 ≤ T → IntegrableOn (fun t => ∑' j, K k j * c t j) (Icc 0 T)) ∧
  ∀ k, 1 ≤ k → ∀ t, 0 ≤ t → c t k = c 0 k + ∫ s in (0 : ℝ)..t,
    ((1 / 2) * ∑ i ∈ Finset.Ioo 0 k, K i (k - i) * c s i * c s (k - i) -
      c s k * ∑' j, K k j * c s j)

/-- **Smoluchowski gelation (discrete equation).** Let $c_K > 0$, $\lambda \in (1, 2]$, and let
$c(0) = (c_k(0))_{k \in \mathbb{N}}$ satisfy $c_0(0) = 0$, $c_k(0) \ge 0$, with convergent mass
$M_1(0) = \sum_k k\, c_k(0) > 0$. Then there is $T \ge 0$, depending only on $c_K$, $\lambda$ and
$c(0)$, such that for every kernel $K$ that is symmetric ($K(i, j) = K(j, i)$) and nonnegative and
satisfies $c_K (ij)^{\lambda/2} \le K(i, j) \le C ij$ for all $i, j \ge 1$ and some $C > 0$, every
weak solution $c$ with initial value $c(0)$ has $M_1(t) < M_1(0)$ for some $t \in [0, T]$. In
particular its gelation time $\inf \{t \ge 0 : M_1(t) < M_1(0)\}$ is at most $T$.

The mass $M_1(t)$ is the infinite sum $\sum_k k\, c_k(t)$, taken to be $0$ for a divergent
series.

Sources: N. Fournier, *On gelation for the Smoluchowski coagulation equation*, Comptes Rendus.
Mathématique 363 (2025), 583–591, https://doi.org/10.5802/crmath.738, Sec. 2, Theorem 3 with
Remark 4, pp. 585–586 (every weak solution, in the sense of Definition 1 there, of the equation for
measures on $(0, \infty)$ loses mass by an explicit time when
$H(a) = a \inf \{K(x, y) : x, y \in [a, ra]\}$ satisfies
$\int_{x_0}^\infty H(a)^{-1/2}\, da < \infty$), and Sec. 1, p. 584, crediting M. Escobedo,
S. Mischler and B. Perthame, *Gelation in coagulation and fragmentation models*, Communications in
Mathematical Physics 231 (2002), no. 1, 157–188, https://doi.org/10.1007/s00220-002-0680-9
(not read; unverified) with gelation of every solution for $K(x, y) \ge (xy)^{\lambda/2}$,
$\lambda > 1$; P. Laurençot, *Weak compactness techniques and coagulation equations*, in
*Evolutionary equations with applications in natural sciences*, Lecture Notes in Mathematics 2126,
Springer, 2015, 199–253, https://doi.org/10.1007/978-3-319-11322-7_5, read in the version
arXiv:1801.08312v1, Sec. 1, p. 4, crediting the same work and Jeon (1998) (not read; unverified)
with the gelling case. The statement for the discrete equation, in the weak form above, and the
dependence of $T$ only on $c_K$, $\lambda$ and $c(0)$ are stated here as the claim of these works
and are part of the statement to prove. -/
public theorem_wanted smoluchowski_discrete_gelation (cK lam : ℝ) (hcK : 0 < cK)
    (hlam₁ : 1 < lam) (hlam₂ : lam ≤ 2) (c₀ : ℕ → ℝ) (hc₀0 : c₀ 0 = 0) (hc₀ : ∀ k, 0 ≤ c₀ k)
    (hc₀s : Summable (fun k : ℕ => (k : ℝ) * c₀ k)) (hmass : 0 < ∑' k : ℕ, (k : ℝ) * c₀ k) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (K : ℕ → ℕ → ℝ) (C : ℝ), 0 < C → (∀ i j, K i j = K j i) →
      (∀ i j, 0 ≤ K i j) →
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j →
        cK * ((i : ℝ) * j) ^ (lam / 2) ≤ K i j ∧ K i j ≤ C * i * j) →
      ∀ c : ℝ → ℕ → ℝ, IsSmoluchowskiWeakSolution K c → c 0 = c₀ →
        ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∑' k : ℕ, (k : ℝ) * c t k < ∑' k : ℕ, (k : ℝ) * c₀ k

/-- **Smoluchowski mass conservation (discrete equation).** Let $K$ be a symmetric nonnegative
kernel with $K(i, j) \le C (i + j)$ for all $i, j \ge 1$ and some real $C$. Then for every
$c(0) = (c_k(0))_{k \in \mathbb{N}}$ with $c_0(0) = 0$, $c_k(0) \ge 0$ and convergent mass
$M_1(0) = \sum_k k\, c_k(0)$ there is a weak solution $c$ with initial value $c(0)$ and
$M_1(t) = M_1(0)$ for all $t \ge 0$; so its gelation time is infinite.

Source: P. Laurençot, *Weak compactness techniques and coagulation equations*, in *Evolutionary
equations with applications in natural sciences*, Lecture Notes in Mathematics 2126, Springer, 2015,
199–253, https://doi.org/10.1007/978-3-319-11322-7_5, read in the version arXiv:1801.08312v1,
Sec. 1, p. 3, which reports that $K(i, j) \le \kappa (i + j)$ gives global mass-conserving solutions
of the discrete equations and credits the complete answer for the discrete equations to J. M. Ball
and J. Carr, *The discrete coagulation-fragmentation equations: existence, uniqueness, and density
conservation*, Journal of Statistical Physics 61 (1990), 203–234, https://doi.org/10.1007/bf01013961
(not read; unverified). The statement is stated here as that claim and is a target to prove; the
weak form above is part of the statement to prove. -/
public theorem_wanted smoluchowski_discrete_mass_conservation (K : ℕ → ℕ → ℝ) (C : ℝ)
    (hKs : ∀ i j, K i j = K j i) (hKn : ∀ i j, 0 ≤ K i j)
    (hC : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → K i j ≤ C * (i + j))
    (c₀ : ℕ → ℝ) (hc₀0 : c₀ 0 = 0) (hc₀ : ∀ k, 0 ≤ c₀ k)
    (hc₀s : Summable (fun k : ℕ => (k : ℝ) * c₀ k)) :
    ∃ c : ℝ → ℕ → ℝ, IsSmoluchowskiWeakSolution K c ∧ c 0 = c₀ ∧
      ∀ t, 0 ≤ t → ∑' k : ℕ, (k : ℝ) * c t k = ∑' k : ℕ, (k : ℝ) * c₀ k

/-- **Weak solutions of the continuous Smoluchowski coagulation equation.** For a kernel
$K : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, a function $f(t, x)$ is a weak solution on
$[0, \infty)$ of

$$\partial_t f(t, x) = \frac12 \int_0^x K(x - y, y)\, f(t, x - y)\, f(t, y)\, dy -
  f(t, x) \int_0^\infty K(x, y)\, f(t, y)\, dy \qquad (x > 0)$$

when: for $t \ge 0$, $f(t, x) \ge 0$ for $x > 0$, the function $x \mapsto (1 + x) f(t, x)$ is
integrable on $(0, \infty)$, and $M_1(t) \le M_1(0)$, where
$M_1(t) = \int_0^\infty x f(t, x)\, dx$; for all $T \ge 0$ and $0 < a$, $b \in \mathbb{R}$ the
function $(t, x, y) \mapsto K(x, y)\, f(t, x)\, f(t, y)$ is integrable on
$[0, T] \times [a, b] \times (0, \infty)$; and for every continuous compactly supported $\phi$
whose support lies in $(0, \infty)$ and every $t \ge 0$

$$\int_0^\infty \phi(x) f(t, x)\, dx = \int_0^\infty \phi(x) f(0, x)\, dx +
  \int_0^t \frac12 \int_0^\infty \int_0^\infty K(x, y)\, f(s, x)\, f(s, y)
    \bigl(\phi(x + y) - \phi(x) - \phi(y)\bigr)\, dy\, dx\, ds .$$

An integral of a function that is not integrable is taken to be $0$.

Sources: P. Laurençot, *Weak compactness techniques and coagulation equations*, in *Evolutionary
equations with applications in natural sciences*, Lecture Notes in Mathematics 2126, Springer, 2015,
199–253, https://doi.org/10.1007/978-3-319-11322-7_5, read in the version arXiv:1801.08312v1,
Sec. 3, eqs. (3.1)–(3.2) (the equation) and Sec. 3.2.1, Theorem 3.3, eqs. (3.21)–(3.22) (the weak
form, tested there against all bounded measurable functions, and the mass bound); N. Fournier, *On
gelation for the Smoluchowski coagulation equation*, Comptes Rendus. Mathématique 363 (2025),
583–591, https://doi.org/10.5802/crmath.738, Sec. 2, Definition 1, eqs. (2)–(3) (the weak form for
measures, tested against bounded measurable nonnegative functions). Densities in place of measures,
continuous compactly supported test functions with support in $(0, \infty)$, the local integrability
condition and the inclusion of the mass bound are choices of this definition. -/
def IsContinuousSmoluchowskiWeakSolution (K : ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ t → (∀ x, 0 < x → 0 ≤ f t x) ∧ IntegrableOn (fun x => (1 + x) * f t x) (Ioi 0) ∧
    ∫ x in Ioi 0, x * f t x ≤ ∫ x in Ioi 0, x * f 0 x) ∧
  (∀ T a b : ℝ, 0 ≤ T → 0 < a →
    IntegrableOn (fun p : ℝ × ℝ × ℝ => K p.2.1 p.2.2 * f p.1 p.2.1 * f p.1 p.2.2)
      (Icc 0 T ×ˢ (Icc a b ×ˢ Ioi 0))) ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → ∀ t, 0 ≤ t →
    (∫ x in Ioi 0, φ x * f t x) = (∫ x in Ioi 0, φ x * f 0 x) + ∫ s in (0 : ℝ)..t,
      (1 / 2) * ∫ x in Ioi 0, ∫ y in Ioi 0,
        K x y * f s x * f s y * (φ (x + y) - φ x - φ y)

/-- **Smoluchowski gelation and mass conservation (continuous equation).** Let $f_0 \ge 0$ on
$(0, \infty)$ with $x \mapsto (1 + x) f_0(x)$ integrable on $(0, \infty)$, and write
$M_1(f) = \int_0^\infty x f(x)\, dx$. Consider measurable symmetric nonnegative kernels $K$ on
$\mathbb{R} \times \mathbb{R}$. Then:

1. for all $c_K > 0$ and $\lambda \in (1, 2]$ with $M_1(f_0) > 0$ there is $T \ge 0$, depending only
   on $c_K$, $\lambda$ and $f_0$, such that for every such kernel with
   $c_K (xy)^{\lambda/2} \le K(x, y) \le C xy$ for all $x, y > 0$ and some $C > 0$, every weak
   solution $f$ of the continuous equation with $f(0, \cdot) = f_0$ has
   $M_1(f(t, \cdot)) < M_1(f_0)$ for some $t \in [0, T]$;
2. for every such kernel with $K(x, y) \le C (x + y)$ for all $x, y > 0$ and some real $C$ there
   is a weak solution $f$ with $f(0, \cdot) = f_0$ and $M_1(f(t, \cdot)) = M_1(f_0)$ for all
   $t \ge 0$.

Sources: for item 1, N. Fournier, *On gelation for the Smoluchowski coagulation equation*, Comptes
Rendus. Mathématique 363 (2025), 583–591, https://doi.org/10.5802/crmath.738, Sec. 2, Theorem 3 with
Remark 4, pp. 585–586, and P. Laurençot, *Weak compactness techniques and coagulation equations*, in
*Evolutionary equations with applications in natural sciences*, Lecture Notes in Mathematics 2126,
Springer, 2015, 199–253, https://doi.org/10.1007/978-3-319-11322-7_5, read in the version
arXiv:1801.08312v1, Sec. 3.3, Theorem 3.13, crediting M. Escobedo, S. Mischler and B. Perthame,
*Gelation in coagulation and fragmentation models*, Communications in Mathematical Physics 231
(2002), no. 1, 157–188, https://doi.org/10.1007/s00220-002-0680-9 (not read; unverified); for
item 2, the same notes of Laurençot, Sec. 3.2.2, Theorem 3.6, which gives a nonnegative solution
with $M_1(f(t)) = M_1(f_0)$ for kernels with $0 \le K(x, y) \le \kappa_1 (2 + x + y)$. The cited
sources state gelation for weak solutions tested against all bounded measurable functions; the
statement for the weaker notion of solution above and the dependence of $T$ only on $c_K$, $\lambda$
and $f_0$ are part of the statement to prove. -/
public theorem_wanted smoluchowski_continuous_dichotomy (f₀ : ℝ → ℝ)
    (hf₀ : ∀ x, 0 < x → 0 ≤ f₀ x) (hf₀i : IntegrableOn (fun x => (1 + x) * f₀ x) (Ioi 0)) :
    (∀ cK lam : ℝ, 0 < cK → 1 < lam → lam ≤ 2 → 0 < ∫ x in Ioi 0, x * f₀ x →
      ∃ T : ℝ, 0 ≤ T ∧ ∀ (K : ℝ → ℝ → ℝ) (C : ℝ), Measurable (fun p : ℝ × ℝ => K p.1 p.2) →
        (∀ x y, K x y = K y x) → (∀ x y, 0 ≤ K x y) → 0 < C →
        (∀ x y, 0 < x → 0 < y → cK * (x * y) ^ (lam / 2) ≤ K x y ∧ K x y ≤ C * x * y) →
        ∀ f : ℝ → ℝ → ℝ, IsContinuousSmoluchowskiWeakSolution K f → f 0 = f₀ →
          ∃ t, 0 ≤ t ∧ t ≤ T ∧ ∫ x in Ioi 0, x * f t x < ∫ x in Ioi 0, x * f₀ x) ∧
    ∀ (K : ℝ → ℝ → ℝ) (C : ℝ), Measurable (fun p : ℝ × ℝ => K p.1 p.2) →
      (∀ x y, K x y = K y x) → (∀ x y, 0 ≤ K x y) →
      (∀ x y, 0 < x → 0 < y → K x y ≤ C * (x + y)) →
      ∃ f : ℝ → ℝ → ℝ, IsContinuousSmoluchowskiWeakSolution K f ∧ f 0 = f₀ ∧
        ∀ t, 0 ≤ t → ∫ x in Ioi 0, x * f t x = ∫ x in Ioi 0, x * f₀ x

end WantedExt.Chemistry.ThermodynamicsCoagulation
