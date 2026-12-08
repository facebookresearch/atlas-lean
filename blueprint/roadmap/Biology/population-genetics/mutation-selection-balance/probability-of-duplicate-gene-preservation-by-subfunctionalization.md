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

## Expansion

The following are derived here, not stated in the sources.

- For $z = 1$ the sum is empty and $P_S = 0$, which agrees with the resolution by nonfunctionalization at the first
  fixation in that case.
- With $\mu_r = \mu_c$, the formula gives $P_S = \frac29 \approx 0.222$ for $z = 2$,
  $P_S = \frac34\cdot\frac25 + \frac34\cdot\frac25\cdot\frac13 = 0.4$ for $z = 3$ and $P_S \approx 0.614$ for
  $z = 5$; with $z = 5$ it gives $P_S \approx 0.090$ for $\mu_r = 0.1\mu_c$ and $P_S \approx 0.302$ for
  $\mu_r = 0.3\mu_c$.
- Fix $r = z\mu_r/\mu_c > 0$. Then $P_{S,i} = \frac{r}{1 + r}\prod_{k=1}^{i-1}\frac{t_kr}{1 + 2t_kr}$ with
  $t_k = 1 - k/z \in (0, 1)$, and $t \mapsto tr/(1 + 2tr)$ is increasing, so
  $P_{S,i} \le \frac{r}{1 + r}\bigl(\frac{r}{1 + 2r}\bigr)^{i-1}$ and
  $P_S \le \frac{r}{1 + r}\sum_{i \ge 2}\bigl(\frac{r}{1 + 2r}\bigr)^{i-1} = \bigl(\frac{r}{1 + r}\bigr)^2$ for every
  $z \ge 2$. For fixed $i$, $P_{S,i}$ tends to that bound's $i$-th term as $z \to \infty$, so by dominated convergence
  $P_S \to (r/(1 + r))^2$, which is Lynch and Force's (6); the limit is thus also an upper bound for every $z$.

Statement prerequisites:

- [Fixation chain of a duplicate gene pair in the duplication–degeneration–complementation model](ddc-fixation-chain-of-a-gene-duplicate-pair.md)
- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)

Proof prerequisites:

- [Finite Markov chains satisfy the general Markov property](../../../Probability/markov-chains/finite-markov-chains/to-is-markov-chain.md)
- [Finite-dimensional distributions of a Markov chain](../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)

## Sources

- A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait, "Preservation of duplicate genes by complementary, degenerative mutations", *Genetics* 151 (1999), 1531–1545, <https://doi.org/10.1093/genetics/151.4.1531>: "The probability of subfunctionalization", pp. 1534–1535, (1)–(4).
- M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", *Genetics* 154 (2000), 459–473, <https://doi.org/10.1093/genetics/154.1.459>: p. 462 ($P_n$ and $P_s$); "Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6), pp. 464–466, and Figure 6, p. 466.
