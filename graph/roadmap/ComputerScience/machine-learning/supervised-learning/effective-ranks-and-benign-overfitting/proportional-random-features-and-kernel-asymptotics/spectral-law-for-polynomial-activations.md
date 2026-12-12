# Limiting spectral law of nonlinear random-feature matrices with polynomial activations

In the setting of the [expected spectral moments](expected-spectral-moments-for-polynomial-activations.md), with a
fixed polynomial activation $f$, not depending on $n_1$, with zero Gaussian mean, put

$$\mathfrak m_q = \sum_{I_i, I_j = 0}^{q} \sum_{b=0}^{I_i + I_j + 1} \mathcal{A}(q, I_i, I_j, b)\, \theta_1(f)^b\,
\theta_2(f)^{q-b}\, \psi^{I_i + 1 - q}\, \phi^{I_j} \qquad (q \ge 1).$$

Then $\mathfrak m_q \le C^q$ for a constant $C$, there is a unique probability measure $\mu$ with
$\int x^q \, d\mu = \mathfrak m_q$ for every $q$, it has compact support, and the empirical eigenvalue
distribution $\mu_{n_1}$ of $M$ converges weakly to $\mu$ almost surely. Its Stieltjes transform
$G(z) = \int \frac{d\mu(x)}{x - z}$ satisfies, for $z \in \mathbb C \setminus \mathbb R$,

$$\frac{H(z)}{z} = \frac1z + \frac{G(z) \tilde G(z) (\theta_1(f) - \theta_2(f))}{\psi} +
\frac{G(z) \tilde G(z) \theta_2(f)}{\psi - z G(z) \tilde G(z) \theta_2(f)}, \qquad H(z) = \frac{\psi - 1}{\psi} -
\frac{z}{\psi} G(z),$$

where $\tilde G$ is the Stieltjes transform of the limit $\tilde\mu$ of the empirical eigenvalue distribution of
$\frac1m Y^* Y$.

## Depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)
- [Stieltjes transforms and weak convergence](../../../../../Probability/high-dimensional-probability/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-weak-convergence-criterion.md)

## Proof depends on

- [Expected spectral moments of nonlinear random-feature matrices with polynomial activations](expected-spectral-moments-for-polynomial-activations.md)
- [Concentration of spectral moments of nonlinear random-feature matrices](concentration-of-spectral-moments-for-polynomial-activations.md)
- [Compactly supported measures are determined by their moments](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/ext-of-forall-integral-pow-eq-of-compl-i.md)
- [Moment bounds confine the support](../../../../../Analysis/harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-lt-abs-eq-zero-of-integral-pow-l.md)

## Expansion

A good expansion adds pages for the two steps of Sections 3.6–3.7. First, the bound $\mathfrak m_q \le C^q$: the
source deduces it from the asymptotic count of unlabelled cactus graphs of Ford and Uhlenbeck, and it gives
Carleman's condition, uniqueness and compact support. Second, the fixed-point equation: writing $-G(z) = \frac1z +
\sum_{q \ge 1} \mathfrak m_q z^{-q-1}$ near infinity, the generating function $H$ of the cactus counts satisfies a
recursion obtained by fixing a vertex and the cycle through it, which gives the equation with
$-z G(z) = 1 - \psi + \psi H(z)$ and $-z \tilde G(z) = 1 - \phi + \phi H(z)$. The almost sure weak convergence
combines the expected moments with their concentration: Lemma 3.10 states only convergence in probability, but its
bound $\operatorname{Var} m_q = O(n_1^{-2})$ is summable, so Chebyshev's inequality and the Borel–Cantelli lemma give
$m_q - \mathbb E m_q \to 0$ almost surely for each $q$, and the moments then determine the limit.

## Sources

- L. Benigni and S. Péché, "Eigenvalue distribution of some nonlinear models of random matrices", *Electronic Journal of Probability* 26 (2021), Paper no. 150, 1–37, <https://doi.org/10.1214/21-EJP699>; read in arXiv:1904.03090v3 (13 July 2020), which arXiv links to the journal version; numbering and pages of v3: Theorems 2.2–2.3 and the definitions of $G$, $\tilde G$ and $H$ (Section 2, p. 5), Section 3.6, "Weak
  convergence of the empirical spectral measure", and Section 3.7, "Derivation of the self-consistent equation for
  the Stieltjes transform" (pp. 24–25), which prove Theorems 2.2 and 2.3 for polynomial activations.
