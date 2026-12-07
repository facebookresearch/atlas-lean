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

## Depends on

- [Fixation chain of a duplicate gene pair in the duplication–degeneration–complementation model](ddc-fixation-chain-of-a-gene-duplicate-pair.md)
- [Finite-state Markov chain with a given transition matrix](../../../../Probability/markov-chains/finite-markov-chains/is-finite-markov-chain.md)

## Proof depends on

- [Finite Markov chains satisfy the general Markov property](../../../../Probability/markov-chains/finite-markov-chains/to-is-markov-chain.md)
- [Finite-dimensional distributions of a Markov chain](../../../../Probability/markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)

## Proof sketch

The computation follows Force et al. (p. 1535) and Lynch and Force (pp. 463 and 465); the description of the paths
and the use of the Markov property are derived here. In the initial state each copy has $z$ permitted losses and a
permitted null mutation, so the first fixation is a loss with probability $2z\mu_r/(2\mu_c + 2z\mu_r)$. After
$k \ge 1$ losses by one copy and none by the other, the first copy retains $z - k$ subfunctions, all shared, and the
second copy is the sole carrier of the $k$ others; the permitted fixations are the $z - k$ losses by the first copy, its
null mutation, and the $z - k$ losses by the second copy of subfunctions the first retains, with total rate
$\mu_c + 2(z - k)\mu_r$. A loss by the second copy resolves the chain by subfunctionalization; the null mutation, or for
$k = z - 1$ the loss of the last subfunction of the first copy, resolves it by nonfunctionalization; and for
$k \le z - 2$ a loss by the first copy leads to $k + 1$ losses by it. So every path to subfunctionalization consists of
$i - 1$ losses by one copy followed by one by the other, for some $2 \le i \le z$, and by the Markov property its
probability is the product of the transition probabilities along it. Summing over the paths of each length gives the
factor $z\mu_r/(\mu_c + z\mu_r)$ for the first loss and $(z - k)\mu_r/(\mu_c + 2(z - k)\mu_r)$ for each of the
steps $k = 1, \ldots, i - 1$, which is $P_{S,i}$ with $j = k - 1$. The events for different $i$ are disjoint, and since
the chain is resolved after at most $z$ fixations, the probability of nonfunctionalization is $1 - P_S$.

## Remarks

Force et al. state the result for a gene with more than one subfunction, in the notation $u_r$ and $u_c$: the first
fixation leaves the gene surviving with probability $zu_r/(u_c + zu_r)$, their (1); the probability of
subfunctionalization upon the second event is $P_{S,2}$, their (2); $(z - 1)$ distinct series of mutational events lead
to preservation, the $i$-th consisting of $(i - 1)$ consecutive regulatory-region null mutations on one copy followed by
one on the other, with probability $P_{S,i}$, their (3); and $P_S = \sum_{i=2}^z P_{S,i}$, their (4), the probability of
nonfunctionalization being $1 - P_S$ (p. 1535). They note that the probability of preservation increases with the
number of regulatory regions and with the mutation rate per regulatory region, and that with five subfunctions it is
$0.1$ when the mutation rate per subfunction is $10\%$ of the coding-region null rate and $30\%$ when it is $30\%$ of it
(p. 1535).

Lynch and Force denote the probabilities of nonfunctionalization and subfunctionalization by $P_n$ and $P_s$, which sum
to one (p. 462), derive $P_s = 2(\mu_r/(\mu_c + 2\mu_r))^2$ for two subfunctions under effective neutrality, their (2)
(p. 463), and give $P_{s,i}$ and $P_s = \sum_{i=2}^z P_{s,i}$, their (4) and (5) (p. 465). In their simulations, (2) is
an adequate approximation when $N(\mu_c + \mu_r) < 0.1$ (p. 463), and (5) works very well when
$N(\mu_c + z\mu_r) < 0.01$, with $P_s$ at low $N$ approaching $0.22$, $0.40$ and $0.61$ for two, three and five
subfunctions when $\mu_r/\mu_c = 1$ (p. 465, Figure 6); for two subfunctions they also give a version of (2) that allows
for the conversion of subfunctionalized alleles to null alleles during fixation, their (3), which reduces to (2) when
the probability of conversion is $0$ (p. 464). With $r = z\mu_r/\mu_c$ held constant, they evaluate the limit of (5) as
$z \to \infty$ as $P_s = (z\mu_r/(z\mu_r + \mu_c))^2$, their (6), and conclude that $P_s$ is no greater than $0.11$ for
$r = 0.5$, with upper limits $0.25$ for $r = 1$ and $0.44$ for $r = 2$, and that $P_s \simeq r^2$ for $r \ll 1$
(pp. 465–466).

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

## Sources

- A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait, "Preservation of duplicate genes by complementary, degenerative mutations", *Genetics* 151 (1999), 1531–1545, <https://doi.org/10.1093/genetics/151.4.1531>: "The probability of subfunctionalization", pp. 1534–1535, (1)–(4).
- M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", *Genetics* 154 (2000), 459–473, <https://doi.org/10.1093/genetics/154.1.459>: p. 462 ($P_n$ and $P_s$); "Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6), pp. 464–466, and Figure 6, p. 466.
