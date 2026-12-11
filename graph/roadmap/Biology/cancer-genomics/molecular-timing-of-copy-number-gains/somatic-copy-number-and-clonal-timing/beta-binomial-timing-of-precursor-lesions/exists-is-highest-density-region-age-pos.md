# Highest-density intervals for the ancestor's birth age

Let $a, b > 0$, let $n_j \le n_k$ be
natural numbers ($n_j = 0$ and $n_k = 0$ included) and let $t_k > 0$, and let the posterior law of
the birth age $t_j = t_k r$ be the law of $t_k r$ under the posterior of $r$: the prior
$\mathrm{Beta}(a, b)$ conditioned on the event that a count, $\mathrm{Binomial}(n_k, r)$ given $r$,
equals $n_j$. Write $\alpha = a + n_j$ and $\beta = b + n_k - n_j$, suppose that $\alpha \ge 1$ or
$\beta \ge 1$, and let $g(u) = u^{\alpha - 1} (1 - u)^{\beta - 1} / B(\alpha, \beta)$ for
$0 < u < 1$ and $g(u) = 0$ otherwise, where $B$ is the beta function. Then for every
$\gamma \in (0, 1)$ there are $0 \le L \le U \le t_k$ such that $[L, U]$ is a highest-density region
of mass $\gamma$ for the posterior law of $t_j$ with density $x \mapsto g(x / t_k) / t_k$, and there
are $0 \le L' \le U' \le t_k$ such that $[L', U']$ is one for the posterior law of $t_k - t_j$ with
density $x \mapsto g(1 - x / t_k) / t_k$. Here a highest-density region of mass $\gamma$ for a law
$\mu$ with density $f$ is a Borel set $s$ with $\mu(s) = \gamma$, where $f \ge 0$ is a Lebesgue
density of $\mu$, such that for almost every $x \in s$, $f(y) \le f(x)$ for almost every
$y \notin s$.

## Sources

- S. I. Labidi-Galy et al., “High grade serous ovarian carcinomas originate in the fallopian tube”, Nature Communications 8 (2017), 1093, Results, “Evolutionary timeline of ovarian cancer development”, and Methods, “Estimating an evolutionary timeline”, https://doi.org/10.1038/s41467-017-00962-1, construct 90% highest-posterior-density intervals for the prior $\mathrm{Beta}(34, 1.6)$ and report 90% credible intervals for $t_k - t_j$ under three other priors; S. Jones et al., “Comparative lesion sequencing provides insights into tumor evolution”, PNAS 105 (2008), 4283–4288, https://doi.org/10.1073/pnas.0712345105. The sources do not prove that highest-density intervals exist, nor treat masses other than 90%.
