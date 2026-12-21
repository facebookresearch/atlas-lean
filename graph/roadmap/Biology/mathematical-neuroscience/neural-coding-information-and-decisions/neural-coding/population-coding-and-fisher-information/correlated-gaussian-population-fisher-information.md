# Fisher information of a correlated multivariate Gaussian neural population

For a correlated multivariate Gaussian population response whose mean and positive definite covariance vary smoothly with a scalar stimulus, the exact Fisher information splits into linear mean-coded information plus a quadratic covariance-modulation term.

**Theorem.** Let $r \mid s \sim \mathcal{N}(\mu(s), \Sigma(s))$ be an $\mathbb{R}^N$-valued neural population response indexed by a scalar stimulus $s$ in an open interval $I \subseteq \mathbb{R}$, where $\mu : I \to \mathbb{R}^N$ and $\Sigma : I \to \mathrm{Sym}_N^+(\mathbb{R})$ are $C^1$ and $\Sigma(s)$ is symmetric positive definite for every $s \in I$. Then the Fisher information at $s$ equals

$$
I_F(s) = \mu'(s)^\top \Sigma(s)^{-1} \mu'(s) + \frac{1}{2}\operatorname{tr}\!\Bigl(\bigl(\Sigma(s)^{-1}\Sigma'(s)\bigr)^2\Bigr).
$$

Both terms are nonnegative: the first is the *linear Fisher information* $I_{\mathrm{lin}}(s)$ extractable by locally optimal linear decoders, and the second vanishes if and only if $\Sigma'(s) = 0$.

**Derivation.** Differentiating the Gaussian log-density $-\frac{1}{2}\ln\det(2\pi\Sigma) - \frac{1}{2}u^\top\Sigma^{-1}u$ (with $u = r - \mu(s)$) using $d(\ln\det\Sigma) = \operatorname{tr}(\Sigma^{-1}d\Sigma)$ and $d(\Sigma^{-1}) = -\Sigma^{-1}(d\Sigma)\Sigma^{-1}$ splits the score into an odd linear term $u^\top\Sigma^{-1}\mu'$ and an even centered quadratic form in $u = r - \mu(s) \sim \mathcal{N}(0, \Sigma)$. By Gaussian symmetry the cross expectation vanishes, while Isserlis' theorem gives variance $\frac{1}{2}\operatorname{tr}((\Sigma^{-1}\Sigma')^2)$ for the quadratic piece.

## Depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Fisher information](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Sign rule for noise correlations](../../part-02/part-04/noise-correlations-in-population-codes/sign-rule-for-noise-correlations.md)

## Proof depends on

- [Parametric neural tuning curves and population encoding model](neural-tuning-curve-and-population-response.md)
- [Fisher information](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Sign rule for noise correlations](../../part-02/part-04/noise-correlations-in-population-codes/sign-rule-for-noise-correlations.md)

## Sources

- S. M. Kay, *Fundamentals of Statistical Signal Processing: Estimation Theory*, Prentice Hall, 1993, Ch. 3, §3.9, Eq. (3.31).
- L. F. Abbott and P. Dayan, "The effect of correlated variability on the accuracy of a population code," *Neural Computation* 11(1) (1999), 91–101, Eq. (2.4). <https://doi.org/10.1162/089976699300016827>
