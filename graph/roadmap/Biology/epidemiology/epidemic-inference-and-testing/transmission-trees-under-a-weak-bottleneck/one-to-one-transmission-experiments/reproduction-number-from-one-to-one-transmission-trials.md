# Reproduction number from one-to-one transmission trials

**Setting.** Let $n \ge 1$ and $R_0 > 0$. On a probability space, pair $i$ ($i = 1, \dots, n$) has an infection time $T_i \sim \mathrm{Exp}(R_0)$ and a recovery time $S_i \sim \mathrm{Exp}(1)$, independent of each other, and the pairs $(T_i, S_i)$ are mutually independent. Pair $i$ transmits when $T_i < S_i$, and $K$ is the number of pairs that transmit. Write $R(p) = p/(1-p)$ for $0 \le p < 1$ and $R(1) = \infty$, and, for $0 \le k \le n$, $\ell_k(r) = \binom{n}{k} \left(\frac{r}{r+1}\right)^{k} \left(\frac{1}{r+1}\right)^{n-k}$ for $0 \le r < \infty$, with $\ell_k(\infty) = 1$ if $k = n$ and $\ell_k(\infty) = 0$ otherwise.

**Proposition.** There is $q$ with $0 < q < 1$ such that:

1. every pair transmits with probability $q$, $q = R_0/(R_0 + 1)$ and $R_0 = q/(1 - q)$;
2. $K \sim \mathrm{Binomial}(n, q)$, and for $0 \le k \le n$, $\Pr(K = k) = \binom{n}{k} q^{k} (1-q)^{n-k} = \binom{n}{k} \left(\frac{R_0}{R_0 + 1}\right)^{k} \left(\frac{1}{R_0 + 1}\right)^{n-k} = \ell_k(R_0)$;
3. $p \mapsto p/(1-p)$ is a bijection from $[0, 1)$ onto $[0, \infty)$, and $R$ is a bijection from $[0, 1]$ onto $[0, \infty]$;
4. for $0 \le k \le n$, $\hat p = k/n$ is the unique maximiser of $p \mapsto \binom{n}{k} p^{k} (1-p)^{n-k}$ on $[0, 1]$; $R(\hat p) = k/(n-k)$ if $k < n$ and $R(\hat p) = \infty$ if $k = n$; $R(\hat p)$ is the unique maximiser of $\ell_k$ on $[0, \infty]$; and $\ell_k(r) \to \ell_k(\infty)$ as $r \to \infty$;
5. for $0 < \alpha < 1$, with $L(k)$ and $U(k)$ the Clopper–Pearson limits at level $\alpha$ after $k$ successes in $n$ trials: for $0 \le k \le n$ and $0 \le p \le 1$, $L(k) \le p \le U(k)$ if and only if $R(L(k)) \le R(p) \le R(U(k))$; $\Pr\big(R(L(K)) \le R_0 \le R(U(K))\big) \ge 1 - \alpha$; and for $0 \le k \le n$, $R(L(k)) < \infty$, $R(L(k)) = 0$ if and only if $k = 0$, and $R(U(k)) = \infty$ if and only if $k = n$.

## Remarks

The source's claims beyond the statement above. Nishiura, Yen and Cowling (Materials and Methods, "Stochastic general epidemic model") model each pair by "the so-called “stochastic general epidemic” model", "where N is the total population size (N = 2 in the case of one-to-one experiment) and t represents the multiple of the mean infectious period", and note: "Here it should be noted that the mass action part has been scaled by (N−1), and not by N, because of small population size that requires us to precisely consider the impact of N on the incidence term."

## Expansion

With one infective and one susceptible, the only events are infection of the susceptible (rate $R_0$) and recovery of the infective (rate $1$). The two competing exponential clocks give infection first with probability $R_0/(R_0 + 1)$; once the infective has recovered nothing further can happen, so this is the final-state probability $p_{0,0}(\infty)$ of the differential-difference (Kolmogorov) equations of the stochastic general epidemic started from one susceptible and one infective. The binomial model follows from independence of the pairs, and invariance of maximum likelihood under the reparametrization $R_0 = q/(1-q)$ gives $\widehat{R}_0$. The relation depends on the experimental design (air flow, exchange rate, inoculation dose), so values of $R_0$ are comparable only within a design.

Statement prerequisites:

- [Solution of the Kermack–McKendrick SIR system](../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/is-solution.md)

## Sources

- H. Nishiura, H.-L. Yen and B. J. Cowling, "Sample size considerations for one-to-one animal transmission studies of the influenza A viruses", PLoS ONE 8 (2013), e55358, Materials and Methods, Eqs. (1)–(5), <https://doi.org/10.1371/journal.pone.0055358> (PMCID: PMC3561278).
