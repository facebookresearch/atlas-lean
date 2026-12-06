# Quaternary score and its generalized hypergeometric null

**Table.** Fix a candidate regulator $X$ with putative positive direction. Each of $N$ genes receives a prediction in $\{+,-,r,0\}$ (predicted up, predicted down, regulated by an unsigned edge, not regulated) and an observation in $\{+,-,0\}$ (up, down, unchanged). Let $n_{ab}$ count genes with prediction $a$ and observation $b$, with row margins $q_+, q_-, q_r, q_0$ and column margins $n_+, n_-, n_0$; the margins are fixed by the network and the expression data.

**Scores.**

- Enrichment score: $ES(T) = n_{r+} + n_{r-}$.
- Correctness (ternary) score: $CS(T) = n_{++} + n_{--} - (n_{+-} + n_{-+})$.
- Quaternary score: $QS(T) = n_{++} + n_{--} + n_{r+} + n_{r-} - (n_{+-} + n_{-+})$.

**Theorem.** Assume $n_+ + n_- + n_0 = N$ and draw the observation labels uniformly among the $\binom{N}{n_+,\,n_-,\,n_0}$ labelings with these counts. Every labeling gives a table with margins $q$ and $n$; a table $T$ with these margins arises from $\prod_a \binom{q_a}{n_{a+},\,n_{a-},\,n_{a0}}$ labelings, so

$$P(T) = \frac{\binom{q_+}{n_{++},\,n_{+-},\,n_{+0}}\binom{q_-}{n_{-+},\,n_{--},\,n_{-0}}\binom{q_r}{n_{r+},\,n_{r-},\,n_{r0}}\binom{q_0}{n_{0+},\,n_{0-},\,n_{00}}}{\binom{N}{n_+,\,n_-,\,n_0}},$$

a product of multinomial coefficients over the multinomial count of all labelings. These probabilities sum to $1$ over the tables with these margins, and for every score $S$ the significance of an observed value $S_0$ is $P(S \ge S_0) = \sum_{T:\,S(T) \ge S_0}P(T)$. Moreover:

- If no edge is signed ($q_+ = q_- = 0$), then $QS = ES$ on every table with these margins, $ES$ has the hypergeometric law, with

    $$P(ES = S_0) = \frac{\binom{q_r}{S_0}\binom{q_0}{n_+ + n_- - S_0}}{\binom{N}{n_+ + n_-}} \quad (S_0 \le n_+ + n_-),$$

    the law of Fisher's exact test, and the pooled $2 \times 2$ table of Eq. (4) (unsigned group against not regulated, changed against unchanged) has margins $(q_r, q_0)$ and $(n_+ + n_-, n_0)$.
- If every edge is signed ($q_r = 0$), then $QS = CS$ on every table with these margins.
- For the $2 \times 2$, $2 \times 3$, $3 \times 3$ and $4 \times 3$ tables of the pooled enrichment, unsigned, correctness and quaternary cases, the tables with given margins are exactly the completions of their upper-left blocks that have those margins.

## Expansion

With all margins fixed, a table is determined by how the $n_+$ up-, $n_-$ down- and $n_0$ unchanged labels are distributed among the four prediction groups; the numerator counts the labelings producing a given table. For the enrichment score only the split of the $n_+ + n_-$ changed genes between the unsigned group and the unpredicted group matters, and summing the full table probability over the remaining free cells collapses it to a single hypergeometric term. Adding a constant combination of the free cells to a score shifts but does not reshape its distribution, which is why the quaternary score can count unsigned evidence without changing the inference machinery.

## Sources

- Fakhry CT, Choudhary P, Gutteridge A, Sidders B, Chen P, Ziemek D, Zarringhalam K, "Interpreting transcriptional changes using causal graphs: new methods and their practical utility on public networks", BMC Bioinformatics (2016), Methods, "Approach", Eqs. (1)–(6) and Table 1, <https://doi.org/10.1186/s12859-016-1181-8>, PMCID PMC4995651.
