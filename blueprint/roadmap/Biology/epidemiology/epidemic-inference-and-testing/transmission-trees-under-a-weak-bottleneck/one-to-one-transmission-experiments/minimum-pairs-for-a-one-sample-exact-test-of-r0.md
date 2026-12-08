# Minimum pairs for a one-sample exact test of R0

This page asks how many independent one-to-one transmission pairs an exact one-sided binomial test needs before it can show that the basic reproduction number $R_0$ is larger than a reference value. It also asks what this means for the reference values 1 and 2.

**Setting.** In $n$ independent one-to-one transmission pairs, each made of one infectious and one susceptible animal, the number $K$ of pairs with transmission is $\mathrm{Binomial}(n, q)$ with $q = R_0/(R_0 + 1)$ (see [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)). Here $R_0$ is the basic reproduction number, and $q$ is the probability of transmission in one pair.

**One-sample test.** Let $R_{0,\mathrm{ref}}$ be a given reference value of $R_0$. To test $H_0 \colon R_0 \le R_{0,\mathrm{ref}}$ against $H_1 \colon R_0 > R_{0,\mathrm{ref}}$, put $q_{\mathrm{ref}} = R_{0,\mathrm{ref}}/(R_{0,\mathrm{ref}} + 1)$. The exact one-sided p-value after observing $k$ infected pairs is

$$p(k) = \Pr(K \ge k \,;\, n, q_{\mathrm{ref}}) = \sum_{j = k}^{n} \binom{n}{j} q_{\mathrm{ref}}^{\,j} (1 - q_{\mathrm{ref}})^{n-j},$$

and $H_0$ is rejected at level $\alpha$ when $p(k) \le \alpha$.

**Proposition (minimum sample sizes).** The most extreme outcome $k = n$ has $p(n) = q_{\mathrm{ref}}^{\,n}$, so $H_0$ can be rejected at level $\alpha$ only if $n \ge \log \alpha / \log q_{\mathrm{ref}}$. Consequently:

- for $R_{0,\mathrm{ref}} = 1$ ($q_{\mathrm{ref}} = 1/2$) at $\alpha = 0.05$: $3$ pairs never suffice, even if all three transmit ($p = 1/8 = 0.125$), while $5$ pairs all transmitting give $p = 1/32 \approx 0.031$; at $\alpha = 0.01$ at least $7$ pairs are needed ($2^{-7} \approx 0.0078$, $2^{-6} \approx 0.016$);
- for $R_{0,\mathrm{ref}} = 2$ ($q_{\mathrm{ref}} = 2/3$) at $\alpha = 0.05$: at least $8$ pairs, all transmitting, are needed ($(2/3)^7 \approx 0.059$, $(2/3)^8 \approx 0.039$).

## Depends on

- [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)

## Proof depends on

- [Reproduction number from one-to-one transmission trials](reproduction-number-from-one-to-one-transmission-trials.md)

## Expansion

Because $R_0 \mapsto q$ is strictly increasing, hypotheses about $R_0$ are hypotheses about a binomial proportion, and the exact binomial upper tail is the uniformly most powerful one-sided test statistic. The p-value is smallest when $k = n$, which gives the bound $q_{\mathrm{ref}}^{\,n} \le \alpha$. Thus the common design with three pairs cannot establish $R_0 > 1$, and an observed $k = n$ only bounds $R_0$ from below.

## Sources

- H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358, Methods (Hypothesis testing, Eqs. (8)–(9)) and Results (One-sample comparison, Table 2 and Figure 1), <https://doi.org/10.1371/journal.pone.0055358> (PMCID: PMC3561278).
