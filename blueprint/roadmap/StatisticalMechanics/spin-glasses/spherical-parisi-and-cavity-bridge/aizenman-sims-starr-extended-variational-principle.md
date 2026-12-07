# Aizenman–Sims–Starr extended variational cavity principle

The Aizenman–Sims–Starr cavity scheme lower-bounds the limiting spin-glass free energy by an infimum over random overlap structures (ROSt), converting the Parisi lower bound into ultrametricity of the asymptotic Gibbs overlap array.

Let $\xi(t) = \sum_{p \ge 2} \beta_p^2 t^p$ be an even (or general) mixed $p$-spin covariance polynomial with $\xi(1 + \varepsilon) < \infty$, let $h \in \mathbb{R}$, and let $F_N := N^{-1} \mathbb{E} \log Z_N$ be the quenched free energy of the Ising mixed $p$-spin model on $\{-1, +1\}^N$ (for $\xi(t) = \frac{1}{2}\beta^2 t^2$, the Sherrington–Kirkpatrick model).

A *random overlap structure (ROSt)* $\mathcal{R} = (\mathcal{A}, (v_\alpha)_{\alpha \in \mathcal{A}}, (q_{\alpha, \beta})_{\alpha, \beta \in \mathcal{A}})$ consists of a countable index set $\mathcal{A}$, random probability weights $v_\alpha \ge 0$ with $\sum_{\alpha \in \mathcal{A}} v_\alpha = 1$, and a random positive-semidefinite overlap matrix $(q_{\alpha, \beta})$ with $q_{\alpha, \alpha} = 1$. Given $\mathcal{R}$, let $(z_\alpha)$ and $(y_\alpha)$ be conditionally independent centered Gaussian processes given $\mathcal{R}$ with covariances $\operatorname{Cov}(z_\alpha, z_\beta) = \xi'(q_{\alpha, \beta})$ and $\operatorname{Cov}(y_\alpha, y_\beta) = \theta(q_{\alpha, \beta}) := q_{\alpha, \beta} \xi'(q_{\alpha, \beta}) - \xi(q_{\alpha, \beta})$.

**Theorem (Aizenman–Sims–Starr, 2003; Panchenko, 2013, Theorem 1.3 and §3.5).**

1. (Cavity difference representation.) For every integer $M \ge 1$, the telescoping identity $F_N = \frac{1}{N}\sum_{k = 0}^{N - 1} (\mathbb{E}\log Z_{k + 1} - \mathbb{E}\log Z_k)$ gives

$$
\liminf_{N \to \infty} F_N \ge \liminf_{N \to \infty} \frac{1}{M} \Bigl(\mathbb{E}\log Z_{N + M} - \mathbb{E}\log Z_N\Bigr).
$$

2. (ROSt variational lower bound.) Writing the cavity step $Z_{N+1} / Z_N$ in terms of the $N$-spin Gibbs weights $v_\sigma \propto e^{H_N(\sigma)}$ and overlaps $R(\sigma, \sigma')$ yields the *Aizenman–Sims–Starr extended variational principle*:

$$
\liminf_{N \to \infty} F_N \ge \inf_{\mathcal{R}} \biggl\{\mathbb{E}\log \sum_{\alpha \in \mathcal{A}} v_\alpha \cdot 2\cosh\bigl(h + z_\alpha\bigr) - \mathbb{E}\log \sum_{\alpha \in \mathcal{A}} v_\alpha\, e^{y_\alpha}\biggr\},
$$

where the infimum runs over all random overlap structures $\mathcal{R}$ (in fact, it suffices to restrict to asymptotic Gibbs overlap arrays of the perturbed model).

3. (Bridge from ultrametricity to the Parisi formula.) When $\mathcal{R}$ is a Ruelle probability cascade (whose overlap array is ultrametric), Bolthausen–Sznitman invariance evaluates the right-hand side identically to the Parisi functional $\mathcal{P}(\mu)$, matching Guerra's upper bound and closing the proof of the Parisi formula once ultrametricity of the asymptotic Gibbs overlap array is established.

## Depends on

- [Free energy of the SK model](../sherrington-kirkpatrick-model/free-energy.md): quenched free energy $F_N = N^{-1}\mathbb{E}\log Z_N$
- [The Parisi functional](../sherrington-kirkpatrick-model/parisi-functional.md): Parisi functional $\mathcal{P}$ recovered on Ruelle probability cascades
- [Ruelle probability cascades](ruelle-probability-cascades.md): Ruelle probability cascades as ultrametric random overlap structures
- [Bolthausen–Sznitman invariance of Ruelle probability cascades](ruelle-cascade-bolthausen-sznitman-invariance.md): Bolthausen–Sznitman evaluation of the cavity functional on RPCs

## Proof depends on

- [Bolthausen–Sznitman invariance of Ruelle probability cascades](ruelle-cascade-bolthausen-sznitman-invariance.md): identifying the ROSt functional on a Ruelle cascade with the Parisi functional
- [Guerra's replica-symmetry-breaking bound for the SK model at every system size](../sherrington-kirkpatrick-model/free-energy-le-parisi-functional.md): matching Guerra's RSB upper bound to close the variational principle

## Background

- [The Parisi formula for the SK model](../sherrington-kirkpatrick-model/tendsto-free-energy-parisi.md): Parisi formula for the Sherrington–Kirkpatrick model

## Sources

- M. Aizenman, R. Sims, and S. L. Starr, "Extended variational principle for the Sherrington-Kirkpatrick spin-glass model", *Physical Review B* 68 (2003), 214403, Theorem 1, [doi:10.1103/PhysRevB.68.214403](https://doi.org/10.1103/PhysRevB.68.214403).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, Springer, 2013, Chapter 1, §1.3 and Chapter 3, §3.5, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
