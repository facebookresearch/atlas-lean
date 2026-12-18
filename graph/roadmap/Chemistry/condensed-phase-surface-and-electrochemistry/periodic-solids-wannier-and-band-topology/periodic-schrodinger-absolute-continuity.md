# Bloch–Floquet Decomposition and Thomas Absolute Continuity of Periodic Schrödinger Spectra

A Schrödinger operator with a bounded real periodic potential decomposes into fiber operators over the Brillouin torus, its spectrum is a union of closed bands, and the spectrum is purely absolutely continuous, so there are no eigenvalues at all.

Let $d \ge 1$ and let $V \in L^{\infty}(\mathbb{R}^d)$ be real-valued and $\mathbb{Z}^d$-periodic, $V(x+\gamma) = V(x)$ for all $\gamma \in \mathbb{Z}^d$ and almost every $x$. Let $H = -\Delta + V$ be the self-adjoint operator on $L^2(\mathbb{R}^d)$ with domain $H^2(\mathbb{R}^d)$. Let $\mathbb{T}^d = \mathbb{R}^d / \mathbb{Z}^d$ and let $B = [-\pi,\pi)^d$ be a fundamental domain of the dual lattice $2\pi\mathbb{Z}^d$. For $k \in \mathbb{R}^d$ let $H(k) = (-i\nabla + k)^2 + V$ act on $L^2(\mathbb{T}^d)$ with domain $H^2(\mathbb{T}^d)$.

Then the following hold.

1. (Bloch–Floquet decomposition.) The map $(\mathcal{U}f)(k,x) = \sum_{\gamma \in \mathbb{Z}^d} e^{-ik\cdot(x+\gamma)} f(x+\gamma)$, defined first for Schwartz functions $f$, extends to a unitary operator from $L^2(\mathbb{R}^d)$ onto $L^2(B, (2\pi)^{-d}dk; L^2(\mathbb{T}^d))$, and it satisfies

    $$
    \mathcal{U} H \mathcal{U}^{-1} = \int_B^{\oplus} H(k)\, \frac{dk}{(2\pi)^d}.
    $$

2. (Bands.) Each $H(k)$ is self-adjoint, bounded below and has compact resolvent. Writing its eigenvalues with multiplicity as $E_1(k) \le E_2(k) \le \cdots$, each $E_n$ is continuous and $2\pi\mathbb{Z}^d$-periodic on $\mathbb{R}^d$, $E_n(k) \to \infty$ uniformly in $k$ as $n \to \infty$, and

    $$
    \sigma(H) = \bigcup_{n \ge 1} \left[\min_{k \in B} E_n(k),\ \max_{k \in B} E_n(k)\right].
    $$

3. (Thomas.) No band function is constant on a set of positive Lebesgue measure: for every $n \ge 1$ and every $\lambda \in \mathbb{R}$, the set $\{k \in B : E_n(k) = \lambda\}$ has Lebesgue measure zero. Consequently the spectrum of $H$ is purely absolutely continuous; in particular $H$ has no eigenvalues, embedded or otherwise.

## Context

Bloch's theorem and the band picture are the mathematical foundation of the electronic structure of crystalline solids. Thomas's theorem guarantees that a perfect crystal has no bound or trapped one-electron states, so that electrons in a periodic lattice propagate ballistically and all localization phenomena must come from defects, disorder or external fields.

## Depends on

None.

## Proof depends on

None.

## Expansion

The decomposition follows by computing $\mathcal{U}$ on the Poisson summation formula and checking that it intertwines $-i\nabla$ with $-i\nabla_x + k$ fiberwise; compactness of the resolvent of $H(k)$ comes from the compact embedding $H^2(\mathbb{T}^d) \hookrightarrow L^2(\mathbb{T}^d)$. Continuity of the ordered eigenvalues follows from the min-max principle, since $H(k) - H(k')$ is relatively bounded with relative bound tending to zero as $k' \to k$. The band identity for $\sigma(H)$ is the general spectral theorem for direct integrals of operators depending continuously on the fiber parameter. Thomas's argument complexifies $k$: the family $H(k)$ extends to an analytic family of type (A) in $k \in \mathbb{C}^d$, and for $k = k_1 + i t e_1$ with $t \to \infty$ the operator $H(k) - \lambda$ becomes invertible with inverse norm tending to zero. Analytic Fredholm theory then shows that, for fixed $\lambda$, the set of $k$ at which $\lambda$ is an eigenvalue of $H(k)$ is contained in the zero set of a nontrivial analytic function, which meets the real torus in a Lebesgue-null set. Prerequisites include direct integrals of unbounded operators, analytic perturbation theory of type (A) families, the min-max principle on compact-resolvent operators, and the characterization of absolutely continuous spectrum via Lebesgue-null level sets of band functions.

## Sources

- [L. E. Thomas, Time dependent approach to scattering from impurities in a crystal, Commun. Math. Phys. 33 (1973) 335–343](https://doi.org/10.1007/BF01646745)
- [P. Kuchment, An overview of periodic elliptic operators, Bull. Amer. Math. Soc. 53 (2016) 343–414, Thm. 6.10](https://doi.org/10.1090/bull/1528)
