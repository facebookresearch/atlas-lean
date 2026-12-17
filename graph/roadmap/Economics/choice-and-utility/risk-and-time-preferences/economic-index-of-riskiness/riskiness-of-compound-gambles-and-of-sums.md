# Riskiness of compound gambles and of sums

*Setting.* Gambles and the riskiness $R$ are as on [the riskiness index page](riskiness-index-duality-characterization.md): a gamble takes finitely many values, each with positive probability, at least one negative, and has positive mean; $R(g)$ is the unique positive solution of $\mathbb E[e^{-g/R(g)}] = 1$. $R(g)$ depends only on the distribution of $g$. For gambles $g, h$ and $p \in (0, 1)$, the *compound* $g^p \oplus h^{1-p}$ is a random variable whose distribution is the mixture: it takes each value $x$ with probability $p\,\mathbb P(g = x) + (1-p)\,\mathbb P(h = x)$.

**Proposition.**

1. For gambles $g, h$ and $p \in (0, 1)$, $g^p \oplus h^{1-p}$ is a gamble and $\min\{R(g), R(h)\} \le R(g^p \oplus h^{1-p}) \le \max\{R(g), R(h)\}$.
2. If $g$ and $h$ are independent gambles on one probability space, then $g + h$ is a gamble and $\min\{R(g), R(h)\} \le R(g + h) \le \max\{R(g), R(h)\}$. In particular, if $g$ and $h$ are independent and identically distributed, $R(g + h) = R(g)$.
3. If $g$ and $h$ are gambles on one probability space and $g + h$ is a gamble (it takes a negative value), then $R(g + h) \le R(g) + R(h)$, with equality if and only if $h = t g$ almost surely for some $t > 0$.

## Depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)

## Proof depends on

- [The Aumann–Serrano riskiness index and its axiomatic characterization](riskiness-index-duality-characterization.md)


## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section V.A (riskiness depends only on the distribution), V.F (compound gambles, statement (5.6.1), p. 819) and V.H (sums: i.i.d. sums, statement (5.8.1), subadditivity (5.8.2), pp. 820–821); proofs in Sections X.J, X.K and X.L (pp. 833–834), using the shape of $a \mapsto \mathbb E[e^{-ag}]$ from the proof of Theorem A (Section X.D).
