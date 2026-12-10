# Törnqvist approximation of the impact of shocks

In an [efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md), suppose that on a convex neighborhood $U$ of $\log A$ (in log technologies):

- equilibrium output $Y$ is three times continuously differentiable as a function of $\log A$;
- [Hulten's theorem](hulten-s-theorem.md) holds at every point.

**Theorem.** There are a neighborhood $V \subseteq U$ of $\log A$ and a constant $M$ such that, for every $\Delta$ with $\log(A + \Delta) \in V$ and $h = \log(A + \Delta) - \log A$,

$$\Bigl|\log \frac{Y(A + \Delta)}{Y(A)} - \frac12 \bigl[\lambda(A + \Delta) + \lambda(A)\bigr]^{\top} h\Bigr| \le M\, \|h\|^3.$$

## Depends on

- [Efficient production economy with Hicks-neutral productivity](efficient-production-economy-with-hicks-neutral-productivity.md)

## Proof depends on

- [Hulten's theorem](hulten-s-theorem.md)

## Proof sketch

A proof sets $g(t) = \log Y(\exp(\log A + t h))$ for $t \in [0, 1]$. By Hulten's theorem along the segment, $g'(t) = \lambda(\exp(\log A + th))^{\top} h$, so the left side is $|g(1) - g(0) - \frac12(g'(0) + g'(1))|$, the error of the trapezoidal rule for $\int_0^1 g'$. Taylor's theorem with remainder for $g$ and $g'$ bounds it by $\frac{5}{12} \sup_{[0,1]} |g'''|$, and $|g'''| \le M' \|h\|^3$ on a compact sub-neighborhood. The proof must use Taylor's theorem with Lagrange or integral remainder and choose the neighborhood on which $M$ is uniform.

## Sources

- D. R. Baqaee and E. Farhi, "The macroeconomic impact of microeconomic shocks: beyond Hulten's theorem", *Econometrica* 87(4):1155–1203, 2019, <https://doi.org/10.3982/ECTA15202>: Section 6.2, Proposition 10 and footnote 43, after Törnqvist (1936). The source states the formula "up to the second order in $\Delta$"; this page states that as a cubic error bound. Locators are to NBER Working Paper 23145, revised September 2018, p. 46.
