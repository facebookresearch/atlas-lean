# Posterior mean residual liability

Let $P$ be a probability measure and $\varepsilon$ a measurable random variable with the standard normal law under $P$, the residual liability. For finitely many covariates $j$, with effects $c_j$ on the liability scale, population means $\bar t_j$ and the individual's fixed values $t_j$, and a real $m$, put $\mu(t) = \sum_j c_j(t_j - \bar t_j) + m$, so that the individual's liability is

$$\phi = \mu(t) + \varepsilon,$$

and let the status $z$ be the case indicator of $\phi$ at the threshold $0$: $z = 1$ (a case) when $\phi \ge 0$ and $z = 0$ (a control) otherwise. Write $\varphi$ and $\Phi$ for the standard normal density and distribution function. Then:

1. $P\{z = 1\} = \Phi(\mu(t))$ and $P\{z = 0\} = 1 - \Phi(\mu(t))$, where $0 < \Phi(\mu(t)) < 1$;
2. the mean of $\varepsilon$ under $P$ conditioned on $\{z = 1\}$ is $\varphi(\mu(t))/\Phi(\mu(t))$, and its mean under $P$ conditioned on $\{z = 0\}$ is $-\varphi(\mu(t))/(1 - \Phi(\mu(t)))$;
3. the functions $x \mapsto \varphi(x)/\Phi(x)$ and $x \mapsto -\varphi(x)/(1 - \Phi(x))$ are strictly decreasing on $\mathbb{R}$, so both posterior means strictly decrease as $\mu(t)$ increases.

## Remarks

Zaitlen et al. (Methods, "Liability threshold model" and "Association test using posterior mean value of underlying quantitative trait", Eqs. (1)–(2)) work in the liability threshold model with clinical covariates, $\phi = \sum_j c_j(t_j - \bar t_j) + m + \varepsilon$ with $\varepsilon = \gamma g + N(0, 1)$ for the genotype $g$ of a candidate SNP, in which $\bar t_j$ are population covariate means and $m$ is an affine term fixing the prevalence $\Phi(m)$ at the covariate means; the statement is their model with $\gamma = 0$, as under the null model, and item 2 gives the closed forms of their posterior means $\mathbb{E}[\varepsilon \mid z = 1, t]$ and $\mathbb{E}[\varepsilon \mid z = 0, t]$. By item 3, a case whose covariates already confer high risk needs less residual liability, while a control with high-risk covariates must have a more negative residual to stay below the threshold.

## Expansion

Given $t$, the event $z = 1$ is $\varepsilon \ge -\mu(t)$, which has probability $\Phi(\mu(t))$; the truncated normal mean is $\int_{-\mu}^\infty x \varphi(x)\,dx / \Phi(\mu) = \varphi(-\mu)/\Phi(\mu) = \varphi(\mu)/\Phi(\mu)$, and symmetrically for the lower tail. Monotonicity follows because the inverse Mills ratio $x \mapsto \varphi(x)/(1-\Phi(x))$ is increasing; $\varphi(\mu)/\Phi(\mu)$ is its value at $-\mu$, and $-\varphi(\mu)/(1-\Phi(\mu))$ is minus its value at $\mu$. When age at onset is observed, the residual at the threshold crossing is known exactly and can be used in place of the conditional mean. In Zaitlen et al.'s type 2 diabetes example ($c = 0.08$ per BMI unit, $m = -1.44$, mean BMI $26.5$), a case with BMI $24$ gets posterior mean $2.09$ versus $1.37$ for BMI $35$.

## Sources

- N. Zaitlen, S. Lindström, B. Pasaniuc et al., "Informed conditioning on clinical covariates increases power in case-control association studies", PLoS Genetics 8 (2012), e1003032, Methods "Liability threshold model" and "Association test using posterior mean value of underlying quantitative trait", Eqs. (1)–(2), <https://doi.org/10.1371/journal.pgen.1003032>, PMCID PMC3493452.
