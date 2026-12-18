# Exponential decay of the quartet summary error probability

**Setting.** Let $N$ independent gene trees be generated on a fixed 4-taxon species tree by a gene evolution process that produces the correct unrooted topology with probability $p > 1/3$ and each of the two incorrect topologies with probability $(1-p)/2$. A quartet summary method (ASTRAL) returns the topology occurring most often among the gene trees, breaking ties uniformly. For $p \in (1/3, 1)$ define

$$c = \frac{1}{2 + \sqrt{(1-p)/(2p)}}, \qquad f(p) = -2c \ln c - (1 - 2c)\ln(1 - 2c) + c \ln p + (1 - c) \ln \frac{1-p}{2} \quad \text{(Equation 1)};$$

$f$ is negative on $(1/3, 1)$ and decreases monotonically.

**Theorem 1.** As $N \to \infty$, $\ln P(\text{error}) \sim f(p)\, N$.

**Theorem 3 (finite-$N$ bounds).** Under the conditions of Theorem 1, write $\phi(x) = -2x\ln x - (1-2x)\ln(1-2x) + x\ln p + (1-x)\ln\frac{1-p}{2}$ (so $f(p) = \phi(c)$), and let $c'$ be the nearest number to $c$ with $c'N$ an integer. For every $N$ with $0 < c' < 1/2$,

$$\ln P(\text{error}) \ge \phi(c')\,N - \ln N - \ln\bigl(4\pi c'(1-2c')^{1/2}\bigr) - \frac{2-3c'}{12c'(1-2c')}\,\frac1N + \frac{1}{12N+1},$$

$$\ln P(\text{error}) \le \max_x \Bigl\{\phi(x)\,N + \ln\frac{N+1}{3} - \ln\bigl(2\pi x(1-2x)^{1/2}\bigr) + \frac{1}{12N} - \frac{2}{12xN+1} + \frac{1}{12(1-2x)N+1}\Bigr\}.$$

The proof uses a bounded version of Stirling's formula.

**Theorem 6 (sample complexity under the multispecies coalescent).** If the internal branch of the species tree has length $l$ coalescent units, then $p = 1 - \tfrac23 e^{-l}$, and the minimum number of gene trees for ASTRAL to return the correct species tree with probability at least $1 - \epsilon$ satisfies, as $\epsilon \to 0$,

$$N \sim g(l) \ln \epsilon, \qquad g(l) = \frac{1}{f\big(1 - \tfrac23 e^{-l}\big)}, \qquad g(l) \sim -\tfrac43\, l^{-2} \ \ (l \to 0).$$

**Theorem 5 (many taxa).** Let $S$ be a species tree on $n$ taxa, and assume that for every species quartet the gene evolution process gives the correct topology with probability $> 1/3$ and the two incorrect topologies with equal probability (as in the Setting; true under the multispecies coalescent). Assume also that the process is **positively correlated**: for every internal branch $x$ of $S$, dividing the leaves into clades $A_x, B_x, C_x, D_x$, and any two species quartets $(a_1,b_1,c_1,d_1)$ and $(a_2,b_2,c_2,d_2)$ with one species from each clade, $P[\mathcal E_1 \cap \mathcal E_2] \ge P[\mathcal E_1]\,P[\mathcal E_2]$, where $\mathcal E_i$ is the event that the gene tree restricted to quartet $i$ has topology $((a_i,b_i),(c_i,d_i))$, and likewise for the other two corresponding topologies. The multispecies coalescent is positively correlated. Then $\ln P(\text{error}) \sim \alpha N$ with

$$\max_x f(p_x)\, |A_x||B_x||C_x||D_x| \le \alpha \le f(p_{\min}),$$

where $x$ ranges over internal branches of $S$, $p_x = \max_{a \in A_x,\, b \in B_x,\, c \in C_x,\, d \in D_x} P(\text{correct topology for quartet } (a,b,c,d))$ (the paper's Equation (2)), and $p_{\min}$ is the smallest correct-topology probability over all species quartets.

## Expansion

The counts $(N_1, N_2, N_3)$ of the three topologies are multinomial with probabilities $(p, \tfrac{1-p}{2}, \tfrac{1-p}{2})$. The method errs only if an incorrect topology ties or beats the correct one, and by Cramér-type large deviations the cheapest way is the boundary event $N_1 = N_2 = cN$, $N_3 = (1-2c)N$; maximizing the multinomial exponent $-2c\ln c - (1-2c)\ln(1-2c) + c\ln p + (1-c)\ln\frac{1-p}{2}$ over $c$ gives $\big((1-2c)/c\big)^2 = (1-p)/(2p)$, i.e. the stated $c$, and the value is $f(p)$. Setting $P(\text{error}) = \epsilon$ gives Theorem 6; for short branches $p - 1/3 \approx \tfrac23 l$ and $f(p) \approx -\tfrac34 l^2$. For more taxa, the upper bound uses that correct pluralities on all $\binom n4$ quartets suffice, while the lower bound counts the quartets spanning a single short branch.

## Sources

- Y.-b. Chan, Q. Li, C. Scornavacca, "The large-sample asymptotic behaviour of quartet-based summary methods for species tree inference", Journal of Mathematical Biology 85 (2022) 22, Equation (1), Theorems 1, 3, 5 and 6, <https://doi.org/10.1007/s00285-022-01786-4> (PMC9385842).
