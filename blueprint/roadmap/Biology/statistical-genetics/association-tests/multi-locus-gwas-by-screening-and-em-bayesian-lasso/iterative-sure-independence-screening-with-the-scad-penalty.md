# Iterative sure independence screening with the SCAD penalty

Let $n$, $p$ and $q$ be natural numbers with $2 \le n < p$, let $(\Omega, P)$ be a probability space, let $X \in \mathbb{R}^{n \times p}$ be a genotype matrix whose columns $X_j$ all have positive sample standard deviation (divisor $n - 1$), let $C \in \mathbb{R}^{n \times q}$ be a covariate matrix whose columns span the covariate space $F \subseteq \mathbb{R}^n$, and let $y^{\mathrm{raw}} \in \mathbb{R}^n$ be the raw trait. Let $\mu \in \mathbb{R}$, $\beta \in \mathbb{R}^p$, $\sigma \ge 0$ and $\varepsilon : \Omega \to \mathbb{R}^n$ with $\varepsilon \sim \mathrm{MVN}_n(0, \sigma^2 I)$ under $P$, and suppose that at an outcome $\omega \in \Omega$ the trait corrected by ordinary least squares, $y^{\mathrm{raw}}$ minus its orthogonal projection onto $F$, is

$$y = \mu \mathbf{1} + \sum_{i=1}^{p} X_i \beta_i + \varepsilon(\omega).$$

Let $Z$ be $X$ with each column centred and divided by its sample standard deviation, and let $\tilde y$ be $y$ centred. Fix $\lambda > 0$, $\gamma > 2$, a number of rounds $R \ge 1$, a predicate $\mathrm{sig}(S, c)$ of a set $S$ of SNPs and a real number $c$, and a function $E$ that maps a set $U$ of SNPs, the columns $X_U$ of $X$ in $U$, the design $D = [\mathbf{1} \; C]$ and a trait to a pair of vectors indexed by $U$. For $t \ge 0$ the SCAD penalty is

$$\rho_{\lambda,\gamma}(t) = \begin{cases} \lambda t, & t \le \lambda, \\[2pt] \dfrac{\gamma \lambda t - \tfrac12 (t^2 + \lambda^2)}{\gamma - 1}, & \lambda < t \le \gamma \lambda, \\[6pt] \dfrac{\lambda^2 (\gamma + 1)}{2}, & t > \gamma\lambda. \end{cases}$$

Construct a run of iterative sure independence screening with the SCAD penalty: sets of SNPs $S_0 = \emptyset, S_1, \dots, S_R$ and vectors $\hat\beta^{(0)}, \dots, \hat\beta^{(R-1)} \in \mathbb{R}^p$ such that, for each round $k < R$, with $r_k$ the residual of $\tilde y$ after orthogonal projection onto the span of $\mathbf{1}$ and the columns $Z_j$, $j \in S_k$, and with $T_k$ the set of $j \notin S_k$ for which $Z_j$ and $r_k$ have positive variance and $\mathrm{sig}(S_k, c_{kj})$ holds, $c_{kj}$ being the Pearson correlation of the entries of $Z_j$ and $r_k$, the vector $\hat\beta^{(k)}$ vanishes outside $T_k$ and minimizes

$$\sum_{l=1}^{n} \Bigl(r_{k,l} - \sum_{j \in T_k} Z_{lj} \beta_j\Bigr)^2 + \sum_{j \in T_k} \rho_{\lambda,\gamma}(|\beta_j|)$$

over the vectors $\beta \in \mathbb{R}^p$ that vanish outside $T_k$, and $S_{k+1} = S_k \cup \{ j \in T_k : \hat\beta^{(k)}_j \ne 0 \}$; together with the union $U = S_0 \cup \dots \cup S_R$ and the value $E(U, X_U, D, y^{\mathrm{raw}})$.

## Sources

- Tamba CL, Ni YL, Zhang YM. Iterative sure independence screening EM-Bayesian LASSO algorithm for multi-locus genome-wide association studies. *PLoS Computational Biology* (2017), Methods, "Genetic model", "SCAD" (equations (1)–(4)) and "Iterative Sure Independence Screening-EM Bayesian LASSO". DOI <https://doi.org/10.1371/journal.pcbi.1005357>. PMCID PMC5308866.
- Fan J, Li R. Variable selection via nonconcave penalized likelihood and its oracle properties. *Journal of the American Statistical Association* 96:1348–1360 (2001). DOI <https://doi.org/10.1198/016214501753382273>.
