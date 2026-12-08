# Admixture ML estimator as stable fixed point

This page concerns an EM-type iteration for the admixture proportions of one individual when the allele frequencies of the ancestral populations are known. It asks how the fixed points of this iteration, and their stability, relate to the maximizers of the scaled log-likelihood of the proportions.

**Setting.** An individual's genome descends from $K$ ancestral populations with admixture proportions $q \in \mathbb{S}$. Here $\mathbb S = \{q \in \mathbb R^K : q_k \ge 0 \text{ for all } k,\ q_1 + \dots + q_K = 1\}$ is the simplex in $\mathbb R^K$, and its interior $\mathbb S^\circ$ is the set of points of $\mathbb S$ with all $q_k > 0$. At marker $m = 1, \dots, M$ with alleles $i = 1, \dots, I$, population $k$ has allele frequencies $p_{k\cdot m} = (p_{kim})_{i=1,\dots,I}$, with $p_{kim} \ge 0$ and $\sum_i p_{kim} = 1$, and each of the two allele copies independently comes from population $k$ with probability $q_k$. For genotype counts $x_{im} \in \{0,1,2\}$ with $\sum_i x_{im} = 2$, the log-likelihood scaled by $1/(2M)$ is, up to a constant depending only on $x$,

$$
\ell(p, q \mid x) = \frac{1}{2M}\sum_{m=1}^{M}\sum_{i=1}^{I} x_{im}\log\Bigl(\sum_{k=1}^{K} q_k\,p_{kim}\Bigr).
$$

Assume (A1) whenever $x_{im} > 0$ some $p_{kim} > 0$, and (A2, identifiability) for every $s \in \mathbb R^K \setminus \{0\}$ with $\sum_k s_k = 0$ there are $i, m$ with $x_{im} > 0$ and $\sum_k s_k p_{kim} \ne 0$, so that no reference population is a mixture of the others on the observed alleles. Write $\nabla_q\ell(p, q \mid x) \in \mathbb R^K$ for the gradient of $\ell$ with respect to $q$, with entries $\partial \ell(p, q \mid x)/\partial q_k$, and $\operatorname{diag}(q)$ for the diagonal matrix with $q_1, \dots, q_K$ on its diagonal.

With the scaled likelihood, the EM-type map $L(q) = \operatorname{diag}(q)\,\nabla_q\ell(p, q \mid x)$, with entries $L(q)_k = q_k\,\partial \ell(p, q \mid x)/\partial q_k$, maps $\mathbb S$ to itself, since its entries sum to $\frac1{2M}\sum_{i,m} x_{im} = 1$. A fixed point of $L$ is a point $q^*$ with $L(q^*) = q^*$. It is locally stable when the iterates $L(q), L(L(q)), \dots$ converge to $q^*$ for every starting point $q \in \mathbb S$ close enough to $q^*$. A global maximizer of $\ell(p, \cdot \mid x)$ maximizes it on all of $\mathbb S$, and a local maximizer maximizes it on a neighbourhood of $q^*$ in $\mathbb S$.

**Theorem.** Under (A1) and (A2), for $q^* \in \mathbb S^\circ$ the following are equivalent: $q^*$ is the global maximizer of $\ell(p, \cdot \mid x)$; $q^*$ is a local maximizer; $q^*$ is a locally stable fixed point of $L$; $q^*$ is the unique locally stable fixed point of $L$.

## Depends on

None.

## Proof depends on

- [Unique maximizer of the admixture likelihood](unique-maximizer-of-the-admixture-likelihood.md)

## Sources

- Peter Pfaffelhuber and Angelika Rohde, "A central limit theorem concerning uncertainty in estimates of individual admixture", *Theoretical Population Biology* 148 (2022), 28–39, <https://doi.org/10.1016/j.tpb.2022.09.003>. Numbering as in the preprint arXiv:2110.08348v2, <https://arxiv.org/abs/2110.08348v2>: Theorem 2.
