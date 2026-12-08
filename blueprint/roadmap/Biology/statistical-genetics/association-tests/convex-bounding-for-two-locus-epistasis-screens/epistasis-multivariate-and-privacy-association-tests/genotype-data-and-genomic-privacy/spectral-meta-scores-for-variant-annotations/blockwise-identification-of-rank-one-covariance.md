# Blockwise identification of rank-one covariance

This page is about recovering the rank-one between-component part of the covariance matrix of standardized annotation scores. The scores fall into blocks that are conditionally independent of each other given functional status. The page asks whether the covariances between scores in different blocks determine that rank-one matrix.

**Setting.** Let $Z_v = (Z_{v1},\dots,Z_{vk})$, $v = 1,\dots,m$, be i.i.d. vectors of $k$ functional annotation scores of variants, standardized so that each score has mean $0$ and variance $1$. Let $C_v \in \{0,1\}$ be the unobserved functional status of variant $v$, and let $\pi = P(C_v = 1) \in (0,1)$. For score $j$, let $\mu_{j0}$ be its mean given $C_v = 0$, and let $\mu_0 = (\mu_{10},\dots,\mu_{k0})$ be a row vector. Let $Q = [q_{ij}]$ be the covariance matrix of the scores, so $q_{ij}$ is the covariance of scores $i$ and $j$. Let

$$R = \frac{1-\pi}{\pi}\,\mu_0^{\mathsf T}\mu_0 = [r_{ij}],$$

so $r_{ij}$ is the $(i,j)$ entry of $R$. In $q_{ij}$, $r_{ij}$, $t_i$ and $t_j$, the indices $i, j \in \{1,\dots,k\}$ label scores. The blocks $B_1, B_2, B_3, \dots$ are nonempty, pairwise disjoint sets of score indices whose union is $\{1,\dots,k\}$. The unknowns $t_1,\dots,t_k$ are real numbers, one for each score, and $t_i$, $t_j$ are those of scores $i$ and $j$.

**Lemma.** Suppose the scores split into three or more nonempty disjoint exhaustive blocks $B_1, B_2, B_3, \dots$ such that scores in different blocks are conditionally independent given $C_v$ (scores within a block may be dependent), and suppose $q_{ij} \neq 0$ whenever $i$ and $j$ are in different blocks. Writing $|q_{ij}| = e^{t_i} e^{t_j}$, the system
$$\log|q_{ij}| = t_i + t_j \qquad (i, j \text{ in different blocks})$$
has a unique solution $t_1,\dots,t_k$. Hence every entry of $R$, including within-block and diagonal entries, is identified up to sign from between-block covariances by $|r_{ij}| = e^{t_i + t_j}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Conditional independence between blocks kills the within-component covariances between scores in different blocks, so $q_{ij} = r_{ij}$ for such scores. For identification, take scores $i \in B_1$, $j \in B_2$ and $l \in B_3$. This gives $t_i = \tfrac12(\log|q_{ij}| + \log|q_{il}| - \log|q_{jl}|)$, which fixes every $t_i$. With only two blocks, the system is invariant under $t_i \mapsto t_i + c$ on one block and $t_j \mapsto t_j - c$ on the other, for any real constant $c$, so three blocks are needed.

## Sources

- I. Ionita-Laza, K. McCallum, B. Xu, J. D. Buxbaum, "A spectral approach integrating functional genomic annotations for coding and noncoding variants", Nature Genetics 48:214–220 (2016), Methods, section "Blockwise conditional independence among individual functional scores", Lemma 1, <https://doi.org/10.1038/ng.3477>, PMCID PMC4731313.
