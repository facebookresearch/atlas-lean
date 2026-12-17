# Diluting a gamble does not change its riskiness

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md); $R(g)$ depends only on the distribution of $g$. For a gamble $g$ and $p \in (0, 1)$, the *diluted gamble* $g^p$ is a random variable that yields $g$ with probability $p$ and $0$ with probability $1 - p$: it takes each value $x \ne 0$ with probability $p\,\mathbb P(g = x)$, and $0$ with probability $p\,\mathbb P(g = 0) + 1 - p$.

**Proposition.** Let $g$ be a gamble and $p \in (0, 1)$.

1. $g^p$ is a gamble and $R(g^p) = R(g)$.
2. For every agent $u$ (as on the riskiness index page) and every wealth $w$, $u$ accepts $g^p$ at $w$ if and only if it accepts $g$ at $w$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.E (diluted gambles), p. 819.
