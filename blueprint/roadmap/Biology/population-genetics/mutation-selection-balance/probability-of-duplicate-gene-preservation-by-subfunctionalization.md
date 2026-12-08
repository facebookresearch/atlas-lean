# Probability of duplicate-gene preservation by subfunctionalization

Let $z \ge 2$, $\mu_r > 0$ and $\mu_c > 0$, and let $X_0, X_1, \ldots$ be the
[fixation chain of the DDC model](ddc-fixation-chain-of-a-gene-duplicate-pair.md) with $z$ subfunctions and rates
$\mu_r$ and $\mu_c$. For $2 \le i \le z$, the probability that $X$ is resolved by subfunctionalization at the $i$-th
fixation, after $i - 1$ consecutive losses of subfunctions by one copy followed by one loss by the other copy, is

$$P_{S,i} = \Bigl(\frac{z\mu_r}{\mu_c + z\mu_r}\Bigr)\prod_{j=0}^{i-2}\Bigl(\frac{(z - j - 1)\mu_r}{\mu_c + 2(z - j - 1)\mu_r}\Bigr).$$

The probability that $X$ is resolved by subfunctionalization is

$$P_S = \sum_{i=2}^{z} P_{S,i},$$

and the probability that it is resolved by nonfunctionalization is $1 - P_S$. In particular, for $z = 2$,

$$P_S = 2\Bigl(\frac{\mu_r}{\mu_c + 2\mu_r}\Bigr)^2.$$

## Sources

- A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait, "Preservation of duplicate genes by complementary, degenerative mutations", *Genetics* 151 (1999), 1531–1545, <https://doi.org/10.1093/genetics/151.4.1531>: "The probability of subfunctionalization", pp. 1534–1535, (1)–(4).
- M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", *Genetics* 154 (2000), 459–473, <https://doi.org/10.1093/genetics/154.1.459>: p. 462 ($P_n$ and $P_s$); "Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6), pp. 464–466, and Figure 6, p. 466.
