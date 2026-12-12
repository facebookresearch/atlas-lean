# Quantile credible intervals for the ancestor's birth age

Let $a, b > 0$, let
$n_j \le n_k$ be natural numbers and let $t_k > 0$. The posterior law of the birth age
$t_j = t_k r$ is the law of $t_k r$ under the posterior of $r$: the prior $\mathrm{Beta}(a, b)$
conditioned on the event that a count, $\mathrm{Binomial}(n_k, r)$ given $r$, equals $n_j$. Let
$F$ be the distribution function of $\mathrm{Beta}(a + n_j, b + n_k - n_j)$ and
$Q(u) = \inf \lbrace x \in \mathbb{R} : u \le F(x) \rbrace$ for $0 < u < 1$. Then for all
$0 < p \le q < 1$, the posterior law of $t_j$ gives $[t_k Q(p), t_k Q(q)]$ mass $q - p$, and the
posterior law of $t_k - t_j$ gives $[t_k (1 - Q(q)), t_k (1 - Q(p))]$ mass $q - p$. Both masses
are $0$ when $p = q$, and $n_k = 0$ is allowed.

## Sources

- S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”, https://doi.org/10.1038/s41467-017-00962-1, construct highest-posterior-density intervals from this posterior; S. Jones et al., “Comparative lesion sequencing provides insights into tumor evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do not prove the masses of quantile intervals.
