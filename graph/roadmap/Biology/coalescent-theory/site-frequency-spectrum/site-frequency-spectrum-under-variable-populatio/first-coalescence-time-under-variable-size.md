# First-coalescence means of the variable-size coalescent

In the variable-size coalescent with positive relative size $\eta$, $1/\eta$ locally integrable, and clock $R$ (the [cumulative coalescence intensity](cum-rate.md) $R = R_\eta$), for a sample of $m \ge 2$ lineages the time $T_{m,m} \in [0, \infty]$ until the first coalescence, with $T_{m,m} = \infty$ if no coalescence ever occurs, satisfies $P(T_{m,m} > t) = \exp(-\binom m2 R(t))$ for all $t \ge 0$, since the $\binom m2$ pairs each coalesce at rate $1/\eta$ until the first event. Hence, by the layer-cake formula, in $[0, \infty]$,

$$E[T_{m,m}] = \int_0^\infty \exp\Bigl(-\binom m2 R(t)\Bigr)\, dt$$

(Polanski and Kimmel 2003; Bhaskar and Song 2014, eq. (3), which obtains it by integration by parts when $E[T_{m,m}] < \infty$). When this mean is finite, it equals the real first-coalescence quantity $c_m$ of the [linked definition](first-coal-mean.md), which connects the analytic definition of $c_m$ to the genealogical process. When it is infinite, the identification fails: for $\eta(t) = e^t$ and $m = 2$, $R(\infty) = 1$, no coalescence occurs with probability $e^{-1}$, the mean is infinite, and $c_2$ is $0$ only by the convention of that definition.

## Depends on

- [Expected time to the first coalescence](first-coal-mean.md)
- [Cumulative coalescence intensity](cum-rate.md)

## Proof depends on

- [Survival-integral form of the first-coalescence quantity $c_m$](first-coal-mean-eq-integral.md)
- [Clock and epoch lengths of the variable-size coalescent](deterministic-coalescent-time-change.md)

## Expansion

- Prove that when $R(t)\to\infty$ as $t\to\infty$, the first holding time of a sample of $m$ lineages in the variable-size coalescent is $\Lambda^{-1}(S_m)$, where $\Lambda=R$ is the integrated coalescence intensity of the relative size $\eta$, $\Lambda^{-1}$ is its inverse, and $S_m$ is the first holding time of the constant-size coalescent, exponential with rate $\binom m2$ ([Clock and epoch lengths of the variable-size coalescent](deterministic-coalescent-time-change.md)).
- Prove that when $R(\infty)<\infty$, the first holding time of a sample of $m$ lineages is $R^{-1}(S_m)$ for the generalized inverse $R^{-1}(e)=\inf\{t\ge0:R(t)\ge e\}$ with $\inf\emptyset=\infty$ (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
- Prove that for the generalized inverse $R^{-1}(e)=\inf\{t\ge0:R(t)\ge e\}$, with $\inf\emptyset=\infty$, of the continuous nondecreasing clock $R$, one has $R^{-1}(e)>t$ if and only if $e>R(t)$, for all $t,e\ge0$ (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
- Prove that $P(T_{m,m}>t)=P(S_m>R(t))$ for all $t\ge0$ (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
- Prove that every random variable $Y$ with values in $[0,\infty]$ satisfies $E[Y]=\int_0^\infty P(Y>t)\,dt$ in $[0,\infty]$ (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
- Prove that $c_m(\eta)=\int_{(0,\infty)}\exp\bigl(-\binom m2R_\eta(s)\bigr)\,ds$ for every real function $\eta$ and every natural number $m$, with the convention that a non-integrable integrand has integral $0$ ([Survival-integral form of the first-coalescence quantity $c_m$](first-coal-mean-eq-integral.md)).
- Prove that when $\int_0^\infty\exp\bigl(-\binom m2R(t)\bigr)\,dt<\infty$ in $[0,\infty]$, the integrand is integrable on $(0,\infty)$ and its integral there equals that value (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
- Prove that for $\eta(t)=e^t$ the clock is $R(t)=1-e^{-t}$ for all $t\ge0$ (not covered in Bhaskar and Song, 2014, arXiv:1309.5056v3, Section 2.1).
4. Identifiability of piecewise-constant histories from $(c_2, \dots, c_n)$ ([Bhaskar–Song identifiability](size-fn-eq-of-first-coal-mean-eq.md)) as the downstream use.

## Sources

- Original result: A. Polanski and M. Kimmel, New explicit expressions for relative frequencies of single-nucleotide polymorphisms with application to statistical inference on population growth, Genetics 165 (2003), 427–436. <https://doi.org/10.1093/genetics/165.1.427> The formula follows Bhaskar and Song (2014), eq. (3).
- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493, eqs. (1) and (3). <https://arxiv.org/abs/1309.5056>
- A. Bhaskar and Y. S. Song, arXiv:1309.5056v3 (2014), read; published as Ann. Statist. 42 (2014), 2469–2493.
