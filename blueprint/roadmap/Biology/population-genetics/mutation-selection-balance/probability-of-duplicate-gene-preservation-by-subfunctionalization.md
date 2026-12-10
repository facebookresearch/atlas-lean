# Probability of duplicate-gene preservation by subfunctionalization

Let $z \ge 2$, $\mu_r > 0$ and $\mu_c > 0$, and let $X_0, X_1, \ldots$ be the
[fixation chain of the DDC model](ddc-fixation-chain-of-a-gene-duplicate-pair.md) with $z$ subfunctions and rates
$\mu_r$ and $\mu_c$. For $2 \le i \le z$, the probability that $X$ is first resolved, by subfunctionalization, at the
$i$-th fixation is

$$P_{S,i} = \Bigl(\frac{z\mu_r}{\mu_c + z\mu_r}\Bigr)\prod_{j=0}^{i-2}\Bigl(\frac{(z - j - 1)\mu_r}{\mu_c + 2(z - j - 1)\mu_r}\Bigr).$$

The probability that $X$ is resolved by subfunctionalization is

$$P_S = \sum_{i=2}^{z} P_{S,i},$$

and the probability that it is resolved by nonfunctionalization is $1 - P_S$. In particular, for $z = 2$,

$$P_S = 2\Bigl(\frac{\mu_r}{\mu_c + 2\mu_r}\Bigr)^2.$$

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

## Sources

- A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait, "Preservation of duplicate genes by complementary, degenerative mutations", *Genetics* 151 (1999), 1531–1545, <https://doi.org/10.1093/genetics/151.4.1531>: "The probability of subfunctionalization", pp. 1534–1535, (1)–(4).
- M. Lynch and A. Force, "The probability of duplicate gene preservation by subfunctionalization", *Genetics* 154 (2000), 459–473, <https://doi.org/10.1093/genetics/154.1.459>: p. 462 ($P_n$ and $P_s$); "Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6), pp. 464–466, and Figure 6, p. 466.
