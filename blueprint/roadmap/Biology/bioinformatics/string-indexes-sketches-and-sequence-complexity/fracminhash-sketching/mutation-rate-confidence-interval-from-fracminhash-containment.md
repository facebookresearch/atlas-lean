# Mutation-rate confidence interval from FracMinHash containment

**Simple mutation model.** Let $S$ have $L$ $k$-mers, treated as $L$ distinct labels, and let $S'$ be obtained by marking each of the $L+k-1$ positions independently with probability $p \in (0,1)$; every $k$-span containing at least one marked position yields in $S'$ a new label, distinct from all labels of $S$ and from every other label of $S'$, while every unmarked $k$-span keeps its label. There is no alphabet bound on the labels. Let $A$ and $B$ be the label sets of $S$ and $S'$, and $N_{\mathrm{mut}}$ the number of $k$-spans containing at least one marked position; then, by construction, $|A \setminus B| = N_{\mathrm{mut}}$ and $|A\cap B| = L - N_{\mathrm{mut}}$. Each $k$-span is mutated with probability $q = 1 - (1-p)^k$, and $1-p$ is the expected average nucleotide identity. The sketching randomness is independent of the mutation randomness, and $C_{\mathrm{frac}}$ is the [debiased FracMinHash containment](fracminhash-containment-estimator.md) with scale factor $0 < s < 1$; it is defined, and equal to $0$, also when $A \cap B = \emptyset$. All expectations and probabilities below are unconditional, over both the mutation and the sketching randomness.

The source states the model for DNA: "Given a nonempty sequence $S$ on the alphabet $\{A, C, T, G\}$ and a $k$-mer size such that each $k$-mer in $S$ is unique", with a substituted nucleotide at each marked position, and it assumes that "$S'$ does not contain repeated $k$-mers either" and that there are "no spurious matches". Over a four-letter alphabet at most $4^k$ $k$-mers are distinct, so no such sequence exists once $L > 4^k$, and the limits $L \to \infty$ with $k$ fixed in Theorems 7–8 would be vacuous; in the DNA form the no-repeat and no-spurious-match conditions are moreover conditions on the mutation outcome. The page therefore states Theorems 5–8 in the abstract label model above, in which these conditions hold by construction. A DNA sequence with $L \le 4^k$ distinct $k$-mers is the finite-$L$ application: whenever its mutated $k$-mers are new and pairwise distinct, its $k$-mer sets are those of the label model.

The source states Theorems 5–8 for sets "such that $A \cap B$ is nonempty". Read as a hypothesis, this conditions on an event of the mutation process, and the conditional mean differs from $(1-p)^k$: for $L = k = 1$, conditioning on $A \cap B \ne \emptyset$ forces $N_{\mathrm{mut}} = 0$ and gives conditional mean $1$, not $1-p$. The page therefore drops that clause and states the unconditional identities, which are what the source's proofs compute (the tower property over all values of $N_{\mathrm{mut}}$).

**Theorem 5 (mean).** $\ \mathbb{E}[C_{\mathrm{frac}}(A,B)] = (1-p)^k$, so $\hat p = 1 - C_{\mathrm{frac}}(A,B)^{1/k}$ is a point estimate of $p$.

**Theorem 6 (variance).** With $N = N_{\mathrm{mut}}$, to the same first order as the fixed-set variance formula,

$$\operatorname{Var}[C_{\mathrm{frac}}(A,B)] \approx \frac{1-s}{s\,L^3\big(1-(1-s)^L\big)^2}\big(L\,\mathbb{E}[N] - \mathbb{E}[N^2]\big) + \frac{\operatorname{Var}(N)}{L^2},$$

where the moments of $N$ are those under the simple mutation model.

**Theorems 7–8 (test and confidence interval).** Let $\sigma_p^2$ denote the right side of Theorem 6 evaluated at mutation rate $p$ (with the factor $\big(1-(1-s)^L\big)^2$), and $z_\alpha = \Phi^{-1}(1-\alpha/2)$. As $L \to \infty$ with $p$, $k$, $s$ fixed, $\Pr\big[(1-p)^k - z_\alpha\sigma_p \le C_{\mathrm{frac}} \le (1-p)^k + z_\alpha\sigma_p\big] \to 1-\alpha$. Inverting, for an observed $C_{\mathrm{frac}}$ and $L$ large enough the equations

$$C_{\mathrm{frac}} = (1-p_{\mathrm{low}})^k - z_\alpha\sigma_{p_{\mathrm{low}}},\qquad C_{\mathrm{frac}} = (1-p_{\mathrm{high}})^k + z_\alpha\sigma_{p_{\mathrm{high}}}$$

have unique solutions, and $\lim_{L\to\infty}\Pr[p_{\mathrm{low}} \le p \le p_{\mathrm{high}}] = 1-\alpha$.

The source's Theorem 8 prints the two equations with the opposite signs, "$C_{\mathrm{frac}}(A,B)=(1-p_{\mathrm{low}})^k+z_\alpha\sqrt{\cdots}$" and "$C_{\mathrm{frac}}(A,B)=(1-p_{\mathrm{high}})^k-z_\alpha\sqrt{\cdots}$", followed by "$\lim_{L\to\infty}\Pr[p_{\mathrm{low}}\le p\le p_{\mathrm{high}}]=1-\alpha$". With those signs the limits are swapped: $h(p) = (1-p)^k$ is strictly decreasing and $z_\alpha\sigma > 0$, so $h(p_{\mathrm{low}}) = C_{\mathrm{frac}} - z_\alpha\sigma_{p_{\mathrm{low}}} < C_{\mathrm{frac}} < C_{\mathrm{frac}} + z_\alpha\sigma_{p_{\mathrm{high}}} = h(p_{\mathrm{high}})$ gives $p_{\mathrm{low}} > p_{\mathrm{high}}$, and the event $\{p_{\mathrm{low}} \le p \le p_{\mathrm{high}}\}$ is empty. The page corrects the signs: at the lower endpoint $p_{\mathrm{low}}$ the observed containment lies on the lower edge $(1-p)^k - z_\alpha\sigma_p$ of the band of Theorem 7, and at the upper endpoint $p_{\mathrm{high}}$ on its upper edge $(1-p)^k + z_\alpha\sigma_p$; then $p_{\mathrm{low}} < p_{\mathrm{high}}$, and for $L$ large enough, where both edges are strictly decreasing in $p$ near the true rate, $p_{\mathrm{low}} \le p \le p_{\mathrm{high}}$ holds exactly when $C_{\mathrm{frac}}$ lies in the band at $p$, which is the event of Theorem 7.

The source's Theorem 7 prints the factor $\big(1-(1-s)^2\big)$ in the denominators of $C_{\mathrm{low}}$ and $C_{\mathrm{high}}$, while its Theorems 6 and 8 have $\big(1-(1-s)^L\big)^2$. The page uses the latter in Theorem 7 too, because Theorem 7 is the normal approximation with the variance of Theorem 6, and Theorem 8 inverts it with that same factor.

## Expansion

Conditional on the mutation process, $C_{\mathrm{frac}}$ has mean $1 - N/L$, so the tower property and $\mathbb{E}[N] = Lq$ give Theorem 5. The law of total variance splits the variance into the expected sketching variance, obtained by substituting $n = L - N$, $m = N$ in the fixed-set formula (whose numerator $N(L-N)$ has expectation $L\mathbb{E}[N] - \mathbb{E}[N^2]$), plus the variance of $1 - N/L$. Asymptotic normality of $N_{\mathrm{mut}}$ under the mutation model and of $C_{\mathrm{frac}}$ under sketching for fixed $N$ give the two-sided test, and monotonicity of the bounds in $p$ turns it into an interval. Unlike the Poisson model behind Mash, the model accounts for one substitution destroying up to $k$ overlapping $k$-mers. The interval fails when the two sketches share no hash value, which happens with probability $\mathbb{E}[(1-s)^{L-N}]$.

## Depends on

- [Bias correction, variance and asymptotic normality of the FracMinHash containment estimator](fracminhash-containment-estimator.md)

## Sources

- Rahman Hera M, Pierce-Ward NT, Koslicki D, "Deriving confidence intervals for mutation rates across a wide range of evolutionary distances using FracMinHash", Genome Res (2023), Theorems 5–8, Eqs. (5)–(6) and the section "Setting parameters correctly", <https://doi.org/10.1101/gr.277651.123>, PMCID PMC10538494.
