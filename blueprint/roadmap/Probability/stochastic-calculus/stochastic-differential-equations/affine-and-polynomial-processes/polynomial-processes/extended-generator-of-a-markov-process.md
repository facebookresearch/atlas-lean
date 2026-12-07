# Extended generator of a Markov process

Let $X$ be an $S_\Delta$-valued time-homogeneous Markov process as in the definition of a
[polynomial process](polynomial-process.md), realized as the coordinate process on càdlàg paths with a right-continuous
filtration $(\mathcal F_t)$ and laws $(P^x)_{x \in S_\Delta}$. An operator $\mathcal G$ with domain $\mathcal D_{\mathcal G}$ is the *extended generator* of $X$
if $\mathcal D_{\mathcal G}$ consists of those Borel functions $f : S_\Delta \to \mathbb{R}$ for which there is a function $\mathcal Gf$ such that
$M^f_t = f(X_t) - f(x) - \int_0^t\mathcal Gf(X_s)\,ds$ is well defined and an $(\mathcal F_t, P^x)$-[local martingale](../../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md) for every
$x \in S_\Delta$.

## Depends on

- [Polynomial process](polynomial-process.md)
- [Local martingales and localization](../../../../martingales/quadratic-variation-of-continuous-local-martingales/local-martingales-and-localization.md)

## Proof depends on

None. This page is a definition; it asserts nothing that needs a proof.

## Sources

- C. Cuchiero, M. Keller-Ressel and J. Teichmann, "Polynomial processes and their applications to mathematical finance", *Finance and Stochastics* 16(4):711–740, 2012, <https://doi.org/10.1007/s00780-012-0188-x>, Section 2 (path space and filtration) and Definition 2.3 (after Dynkin).
