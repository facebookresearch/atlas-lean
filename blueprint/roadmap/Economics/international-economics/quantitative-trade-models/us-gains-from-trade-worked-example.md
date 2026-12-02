# Worked example: gains from trade for the United States in 2000

Apply the formula for the [gains from trade relative to autarky](gains-from-trade-relative-to-autarky.md), $\hat W^A = \lambda^{-1/\varepsilon}$. The total gains from trade, the absolute value of the proportional change in real income from the observed equilibrium to autarky, are $1 - \lambda^{-1/\varepsilon}$. The inputs are the source's: a domestic expenditure share $\lambda = 0.93$ (an import penetration ratio of 7 percent) and trade elasticities $\varepsilon \in [-10, -5]$.

**Statement (computational).** For $\lambda = 0.93$, the function $\varepsilon \mapsto 1 - \lambda^{-1/\varepsilon}$ is increasing on $[-10, -5]$, from $1 - 0.93^{1/10}$ at $\varepsilon = -10$ to $1 - 0.93^{1/5}$ at $\varepsilon = -5$. Moreover

$$0.0072 < 1 - 0.93^{1/10} < 0.0073, \qquad 0.0144 < 1 - 0.93^{1/5} < 0.0145,$$

so the gains lie between about $0.72$ and $1.44$ percent.

**Verification.** With $u = -1/\varepsilon \in [1/10, 1/5]$, $0.93^u$ is decreasing in $u$ since $0.93 < 1$, and $u$ is increasing in $\varepsilon$; so $1 - 0.93^u$ is increasing in $u$, hence in $\varepsilon$. The bounds are equivalent to the following inequalities between rational numbers, checked by exact arithmetic:

- $0.9927^{10} < 0.93 < 0.9928^{10}$;
- $0.9855^{5} < 0.93 < 0.9856^{5}$.

The first pair gives $0.9927 < 0.93^{1/10} < 0.9928$ and the second gives $0.9855 < 0.93^{1/5} < 0.9856$.

## Depends on

- [Gains from trade relative to autarky](gains-from-trade-relative-to-autarky.md)

## Proof depends on

No page: the verification is an exact computation, as shown above.

## Sources

- C. Arkolakis, A. Costinot and A. Rodríguez-Clare, "New trade models, same old gains?", *American Economic Review* 102(1):94–130, 2012, <https://doi.org/10.1257/aer.102.1.94>: Introduction, p. 95 ("the total size of the gains from trade ... is simply $1 - \lambda^{-1/\varepsilon}$"; "The import penetration ratio was 7 percent, which implies $\lambda = 0.93$"; estimates "within the range of $-5$ and $-10$"; "gains from trade ranging from 0.7 percent to 1.4 percent"), fn. 1. The inputs $\lambda = 0.93$ and $\varepsilon \in [-10, -5]$ are the source's data; this page computes the range they imply and proves nothing beyond that computation. Read in the published version.
