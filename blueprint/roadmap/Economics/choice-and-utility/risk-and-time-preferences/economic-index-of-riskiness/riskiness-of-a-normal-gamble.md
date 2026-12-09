# Riskiness of a normal gamble

*Setting.* The source extends the riskiness index beyond finitely-valued gambles to random variables $g$ for which $\mathbb E[e^{-a g}]$ exists for every $a > 0$, with $R(g)$ the positive number $r$ satisfying $\mathbb E[e^{-g/r}] = 1$ when there is exactly one ([the riskiness index page](riskiness-index-duality-characterization.md) gives the finite case). Let $g$ be normally distributed with mean $\mu > 0$ and variance $\sigma^2 > 0$, that is, with density

$$\varphi_{\mu,\sigma}(x) = e^{-(x-\mu)^2/(2\sigma^2)}/(\sigma\sqrt{2\pi}),$$

which integrates to $1$.

**Proposition.** $R(g) = \sigma^2/(2\mu) = \operatorname{Var} g/(2\,\mathbb E[g])$: equation (3.1) holds with $r = \sigma^2/(2\mu)$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.G (normal gambles, with footnote 16 extending the definition of a gamble), pp. 819–820; the computation at $a = 2\mu/\sigma^2$ is given there.
