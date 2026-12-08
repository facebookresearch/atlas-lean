# Two-sample Fisher test with 3, 4 or 5 pairs

This page asks which outcomes of a comparison between two groups of one-to-one transmission pairs a two-sided Fisher exact test can call significant at level $0.05$. Each group has the same number $n$ of pairs, and $n$ is $3$, $4$ or $5$.

**Setting.** In each of two groups, $n$ independent one-to-one transmission pairs are observed, each made of one infectious and one susceptible animal. In group $i \in \{1, 2\}$ the number $K_i$ of pairs with transmission is $\mathrm{Binomial}(n, q_i)$ with $q_i = R_{0,i}/(R_{0,i} + 1)$, where $R_{0,i}$ is the basic reproduction number in group $i$ (see [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)). The outcome $a/n$ versus $b/n$ means that $a$ pairs of one group and $b$ pairs of the other group transmit.

**Fisher exact test.** The test conditions on the total number $m = a + b$ of infected pairs. Under $H_0 \colon q_1 = q_2$, all $\binom{2n}{m}$ allocations of the $m$ infected pairs among the $2n$ pairs are equally likely, so the table with $a$ infected pairs in the first group has probability $\binom{n}{a}\binom{n}{m-a}/\binom{2n}{m}$. The two-sided p-value $p$ is the sum of the probabilities of all tables with this total that are not more probable than the observed table. An outcome is significant at level $\alpha$ when $p \le \alpha$.

**Proposition.** Comparing two groups of $n$ pairs each via the two-sided Fisher exact test of $H_0 \colon q_1 = q_2$ (equivalently $R_{0,1} = R_{0,2}$): with $n = 3$ no outcome is significant at $\alpha = 0.05$ (the extreme table $3/3$ versus $0/3$ has $p = 2/\binom{6}{3} = 0.1$); with $n = 4$ only $4/4$ versus $0/4$ is significant ($p = 2/\binom{8}{4} \approx 0.029$); with $n = 5$ exactly the outcomes $5/5$ vs $0/5$, $5/5$ vs $1/5$ and $4/5$ vs $0/5$ are significant (for instance $5/5$ vs $1/5$ gives $p = 12/252 \approx 0.048$).

## Depends on

- [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)

## Proof depends on

- [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)

## Expansion

For two groups the Fisher test conditions on the total number of infected pairs; the most extreme table among $\binom{2n}{n}$ equally likely allocations (and its mirror image) gives the minimum attainable two-sided p-value $2/\binom{2n}{n}$, which is $0.1$ for $n = 3$ and below $0.05$ from $n = 4$ on. Thus the common design with three pairs per group cannot establish a difference between two viruses.

## Sources

- H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358, Methods (Hypothesis testing, Eq. (11)) and Results (Two-sample comparison, Table 3), <https://doi.org/10.1371/journal.pone.0055358> (PMCID: PMC3561278).
