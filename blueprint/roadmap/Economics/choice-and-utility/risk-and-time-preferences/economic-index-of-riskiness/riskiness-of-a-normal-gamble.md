# Riskiness of a normal gamble

*Setting.* The source extends the riskiness index beyond finitely-valued gambles to random variables $g$ for which $\mathbb E[e^{-a g}]$ exists for every $a > 0$, with $R(g)$ the positive number $r$ satisfying $\mathbb E[e^{-g/r}] = 1$ when there is exactly one ([the riskiness index page](riskiness-index-duality-characterization.md) gives the finite case). Let $g$ be normally distributed with mean $\mu > 0$ and variance $\sigma^2 > 0$, that is, with density

$$\varphi_{\mu,\sigma}(x) = e^{-(x-\mu)^2/(2\sigma^2)}/(\sigma\sqrt{2\pi}),$$

which integrates to $1$.

**Proposition.** $\mathbb E[e^{-a g}]$ is finite for every $a > 0$, the equation $\mathbb E[e^{-g/r}] = 1$ has exactly one positive solution $r$, and that solution is

$$R(g) = \frac{\sigma^2}{2\mu} = \frac{\operatorname{Var} g}{2\,\mathbb E[g]}.$$

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

None beyond the statement prerequisites. Completing the square,

$$-a x - (x - \mu)^2/(2\sigma^2) = -(x - (\mu - a\sigma^2))^2/(2\sigma^2) - a\mu + a^2\sigma^2/2,$$

so

$$\mathbb E[e^{-a g}] = \int_{-\infty}^{\infty} e^{-a x} \varphi_{\mu,\sigma}(x)\, dx = e^{-a\mu + a^2\sigma^2/2} \int_{-\infty}^{\infty} \varphi_{\mu - a\sigma^2, \sigma}(x)\, dx = e^{-a\mu + a^2\sigma^2/2},$$

which is finite. For $a > 0$ it equals $1$ exactly when $a(a\sigma^2/2 - \mu) = 0$, that is, when $a = 2\mu/\sigma^2$. So $r = 1/a = \sigma^2/(2\mu)$ is the only positive solution.

The same formula is Mathlib's `mgf_gaussianReal` (moment-generating function $t \mapsto e^{\mu t + v t^2/2}$ at $t = -a$); the page proves what it uses directly. A normal random variable takes infinitely many values, so it is not a gamble in the finite sense of the riskiness index page; the proposition is about the source's extended definition only.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.G (normal gambles, with footnote 16 extending the definition of a gamble), pp. 819–820; the computation is given there.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the moment-generating function of a Gaussian random variable: `ProbabilityTheory.mgf_gaussianReal`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Gaussian/Real.lean#L489.
