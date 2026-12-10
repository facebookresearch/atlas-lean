# Unique maximizer of the admixture likelihood

This page concerns the log-likelihood of one individual's admixture proportions when the allele frequencies of the ancestral populations are known. It asks when this function of the proportions is concave, when it has exactly one maximizer, which is the maximum-likelihood (ML) estimator, and how an interior maximizer can be recognized.

**Setting.** An individual's genome descends from $K$ ancestral populations with admixture proportions $q \in \mathbb{S}$. Here $\mathbb S = \{q \in \mathbb R^K : q_k \ge 0 \text{ for all } k,\ q_1 + \dots + q_K = 1\}$ is the simplex in $\mathbb R^K$, and its interior $\mathbb S^\circ$ is the set of points of $\mathbb S$ with all $q_k > 0$. At marker $m = 1, \dots, M$ with alleles $i = 1, \dots, I$, population $k$ has allele frequencies $p_{k\cdot m} = (p_{kim})_{i=1,\dots,I}$, with $p_{kim} \ge 0$ and $\sum_i p_{kim} = 1$, and each of the two allele copies independently comes from population $k$ with probability $q_k$. For genotype counts $x_{im} \in \{0,1,2\}$ with $\sum_i x_{im} = 2$, the log-likelihood scaled by $1/(2M)$ is, up to a constant depending only on $x$,

$$
\ell(p, q \mid x) = \frac{1}{2M}\sum_{m=1}^{M}\sum_{i=1}^{I} x_{im}\log\Bigl(\sum_{k=1}^{K} q_k\,p_{kim}\Bigr).
$$

Assume (A1) whenever $x_{im} > 0$ some $p_{kim} > 0$, and (A2, identifiability) for every $s \in \mathbb R^K \setminus \{0\}$ with $\sum_k s_k = 0$ there are $i, m$ with $x_{im} > 0$ and $\sum_k s_k p_{kim} \ne 0$, so that no reference population is a mixture of the others on the observed alleles. Write $\nabla_q\ell(p, q \mid x) \in \mathbb R^K$ for the gradient of $\ell$ with respect to $q$, with entries $\partial \ell(p, q \mid x)/\partial q_k$ for $k = 1, \dots, K$. Write $\mathbf 1 = (1, \dots, 1) \in \mathbb R^K$ for the all-ones vector.

**Lemma.** Under (A1), $q \mapsto \ell(p, q \mid x)$ is concave on $\mathbb S$; under (A1) and (A2) it is strictly concave and has a unique maximizer $\hat q$, the ML estimator. A point $q^* \in \mathbb S^\circ$ is the maximizer if and only if $\nabla_q\ell(p, q^* \mid x) = \mathbf 1$: the score vanishes in the tangent directions $s$ with $\sum_k s_k = 0$, while the ambient gradient equals the Lagrange multiplier $1$ in every coordinate.

## Depends on

None.

## Proof depends on

None.

## Sources

- Peter Pfaffelhuber and Angelika Rohde, "A central limit theorem concerning uncertainty in estimates of individual admixture", *Theoretical Population Biology* 148 (2022), 28–39, <https://doi.org/10.1016/j.tpb.2022.09.003>. Numbering as in the preprint arXiv:2110.08348v2, <https://arxiv.org/abs/2110.08348v2>: Lemma 2.5.
