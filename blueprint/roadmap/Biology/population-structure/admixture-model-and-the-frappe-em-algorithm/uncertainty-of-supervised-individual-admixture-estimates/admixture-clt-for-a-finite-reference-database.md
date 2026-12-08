# Admixture CLT for a finite reference database

This page concerns the ML estimate of one individual's admixture proportions when the ancestral allele frequencies are estimated from a finite reference database. It asks how the estimate fluctuates around its value for exact frequencies, to first order and in distribution, as the size of the database grows while the sample is fixed.

**Model.** An individual's genome descends from $K$ ancestral populations with admixture proportions $q \in \mathbb{S}$. Here $\mathbb S = \{q \in \mathbb R^K : q_k \ge 0 \text{ for all } k,\ q_1 + \dots + q_K = 1\}$ is the simplex in $\mathbb R^K$, and its interior $\mathbb S^\circ$ is the set of points of $\mathbb S$ with all $q_k > 0$. At marker $m = 1, \dots, M$ with alleles $i = 1, \dots, I$, population $k$ has allele frequencies $p_{k\cdot m} = (p_{kim})_{i=1,\dots,I}$, with $p_{kim} \ge 0$ and $\sum_i p_{kim} = 1$, and each of the two allele copies independently comes from population $k$ with probability $q_k$. For genotype counts $x_{im} \in \{0,1,2\}$ with $\sum_i x_{im} = 2$, the log-likelihood scaled by $1/(2M)$ is, up to a constant depending only on $x$,

$$
\ell(p, q \mid x) = \frac{1}{2M}\sum_{m=1}^{M}\sum_{i=1}^{I} x_{im}\log\Bigl(\sum_{k=1}^{K} q_k\,p_{kim}\Bigr).
$$

Assume (A1) whenever $x_{im} > 0$ some $p_{kim} > 0$, and (A2, identifiability) for every $s \in \mathbb R^K \setminus \{0\}$ with $\sum_k s_k = 0$ there are $i, m$ with $x_{im} > 0$ and $\sum_k s_k p_{kim} \ne 0$, so that no reference population is a mixture of the others on the observed alleles. Under these assumptions $\ell(p, \cdot \mid x)$ has a unique maximizer $\hat q$ on $\mathbb S$, the limiting maximizer, which is the ML estimator for exactly known frequencies $p$.

In the *supervised* setting $p$ is not known but estimated from a reference database of $2N r_k$ allele copies from population $k$, where $r = (r_1, \dots, r_K) \in \mathbb{S}^\circ$ gives the shares of the populations in the database. Write $P^N = (P^N_{kim})$ for the allele frequencies estimated from this database and $P^N_{k\cdot m} = (P^N_{kim})_{i=1,\dots,I}$. For each $k$ and $m$, let $Z_{km}$ be a random vector in $\mathbb R^I$ that is normal with mean $0$ and covariance matrix $r_k^{-1}(\operatorname{diag}(p_{k\cdot m}) - p_{k\cdot m}p_{k\cdot m}^\top)$, with the $Z_{km}$ independent over $(k, m)$.

**Notation.** $N(0, C)$ is the normal distribution with mean $0$ and covariance matrix $C$, and $\Rightarrow$ is convergence in distribution. For a vector $v$, $\operatorname{diag}(v)$ is the diagonal matrix with the entries of $v$ on its diagonal, and $v^\top$ is the transposed row vector. $\langle a, b\rangle = \sum_k a_k b_k$ is the scalar product in $\mathbb R^K$. $p_{\cdot im} = (p_{1im}, \dots, p_{Kim}) \in \mathbb R^K$ collects the frequencies of allele $i$ at marker $m$ over the populations. $\nabla_q^2\ell(p, q \mid x)$ is the $K \times K$ Hessian of $\ell$ with respect to $q$, $\mathbf 1 = (1, \dots, 1) \in \mathbb R^K$ is the all-ones vector, and $\delta_{ij}$ is $1$ if $i = j$ and $0$ otherwise. $r^{-1} = (1/r_1, \dots, 1/r_K)$, and $\operatorname{diag}\bigl(p_{\cdot im}(\delta_{ij} - p_{\cdot jm})\bigr)$ is the $K \times K$ diagonal matrix with entries $p_{kim}(\delta_{ij} - p_{kjm})$ for $k = 1, \dots, K$. For a count $x \in \{0,1,2\}$ and a vector $p \in [0,1]^K$, $\Delta(x, p)$ is the $K \times K$ matrix defined below.

**Theorem.** Assume (A1) and (A2), and that the limiting maximizer $\hat q$ lies in the interior $\mathbb S^\circ$. Let the estimated frequencies satisfy $P^N \to p$ in probability and $\sqrt{2N}(P^N_{k\cdot m} - p_{k\cdot m}) \Rightarrow Z_{km} \sim N\bigl(0, r_k^{-1}(\operatorname{diag}(p_{k\cdot m}) - p_{k\cdot m}p_{k\cdot m}^\top)\bigr)$, independent over $(k, m)$, and let $\hat Q^N$ maximize $\ell(P^N, \cdot \mid x)$. Then, with $x$ fixed,
$$
\sqrt{4NM}\,(\hat Q^N - \hat q) \Rightarrow N\bigl(0,\ \Sigma_x\,\Gamma_x\,\Sigma_x\bigr), \qquad N \to \infty,
$$
where $\Sigma_x^{-1} = -\nabla_q^2\ell(p, \hat q \mid x)$ is the negative Hessian of the scaled log-likelihood at $\hat q$, and
$$
\Gamma_x = \frac{1}{2M}\sum_{m=1}^M\sum_{i,j=1}^I \Delta(x_{im}, p_{\cdot im})\,\operatorname{diag}(r^{-1})\,\operatorname{diag}\bigl(p_{\cdot im}(\delta_{ij} - p_{\cdot jm})\bigr)\,\Delta(x_{jm}, p_{\cdot jm})^\top, \qquad \Delta(x, p) = x\Bigl(\frac{E_K}{\langle \hat q, p\rangle} - \frac{p\,\hat q^\top}{\langle \hat q, p\rangle^2}\Bigr),
$$
with $E_K$ the $K \times K$ identity, is the covariance of the score obtained by propagating the multinomial sampling covariance of each $P^N_{k\cdot m}$ through the derivative of $\nabla_q\ell$ with respect to $p$. The limit is degenerate along $\mathbf 1$, since $\hat Q^N$ and $\hat q$ both sum to one.

## Depends on

- [Unique maximizer of the admixture likelihood](unique-maximizer-of-the-admixture-likelihood.md)

## Proof depends on

- [Delta method](../../../../Probability/convergence-of-measures/slutsky-s-theorem-and-the-delta-method/delta-method.md)
- [Unique maximizer of the admixture likelihood](unique-maximizer-of-the-admixture-likelihood.md)

## Expansion

Errors in $\hat Q^N$ have two sources: the finite number $M$ of markers in the sample (the usual ML fluctuation) and the finite reference database, which perturbs $p$. The second is a delta-method computation: an interior $\hat q$ solves the first-order condition $\nabla_q \ell(p, q) = \mathbf 1$ (a zero tangent score), so a perturbation $\delta p$ moves the maximizer by $-(\nabla_q^2\ell)^{-1}\nabla_p\nabla_q\ell\,\delta p$ to first order, which produces the sandwich covariance $\Sigma_x\Gamma_x\Sigma_x$. Because reference frequencies enter every marker, reference-panel noise does not average out as fast as sample noise, so for small panels it can dominate the uncertainty of reported ancestry proportions.

## Sources

- Peter Pfaffelhuber and Angelika Rohde, "A central limit theorem concerning uncertainty in estimates of individual admixture", *Theoretical Population Biology* 148 (2022), 28–39, <https://doi.org/10.1016/j.tpb.2022.09.003>. Numbering as in the preprint arXiv:2110.08348v2, <https://arxiv.org/abs/2110.08348v2>: Theorem 1.
