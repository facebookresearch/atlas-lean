# Multivariate finite-support telescoping

Summing a telescoped identity over a multi-index with finite support annihilates the telescoping terms, so the multisum satisfies the recurrence carried by the telescoper.

Let $K$ be a field of characteristic $0$, let $d \ge 1$, and let $F$ and $G_1, \dots, G_d$ be functions on $\mathbb{N} \times \mathbb{Z}^d$ with values in $K$. Let $L(n, S_n) = \sum_{j=0}^{J} a_j(n) S_n^{j}$ with $a_j \in K[n]$, and suppose that

$$
L(n, S_n) F(n, \mathbf{k}) = \sum_{r=1}^{d} \Delta_{k_r} G_r(n, \mathbf{k}), \qquad \Delta_{k_r} G_r(n, \mathbf{k}) = G_r(n, \dots, k_r + 1, \dots) - G_r(n, \mathbf{k}),
$$

for every $n \ge 0$ and every $\mathbf{k} \in \mathbb{Z}^d$. Assume the **finite-support (natural boundary)** hypothesis: for every $n \ge 0$ there is a finite set $T_n \subseteq \mathbb{Z}^d$ with $F(n, \mathbf{k}) = 0$ and $G_r(n, \mathbf{k}) = 0$ for every $r$ and every $\mathbf{k} \notin T_n$. Then the sums

$$
S(n) = \sum_{\mathbf{k} \in \mathbb{Z}^d} F(n, \mathbf{k})
$$

are finite, and

$$
L(n, S_n) S(n) = \sum_{j=0}^{J} a_j(n)\, S(n + j) = 0 \qquad (n \ge 0).
$$

Each summand telescopes: for fixed $r$ and fixed values of the other indices, $\sum_{k_r \in \mathbb{Z}} \Delta_{k_r} G_r = 0$, because only finitely many terms are nonzero.

For $d = 1$ and $L(n, S_n) = S_n - 1$ this is the [finite-support Wilf–Zeilberger telescoping theorem](../../wilf-zeilberger-creative-telescoping/wz-compact-support-telescoping-theorem.md), whose conclusion $S(n + 1) - S(n) = 0$ is the present one for that telescoper.

## Depends on

- [Creative telescoping pair (Z-pair)](../../wilf-zeilberger-creative-telescoping/creative-telescoping-pair.md)
- [Finite-support Wilf–Zeilberger telescoping theorem](../../wilf-zeilberger-creative-telescoping/wz-compact-support-telescoping-theorem.md)

## Proof depends on

- [Finite-support Wilf–Zeilberger telescoping theorem](../../wilf-zeilberger-creative-telescoping/wz-compact-support-telescoping-theorem.md)

## Expansion

Prove the one-index telescoping sum first and iterate it over the $d$ indices, keeping the finite-support hypothesis on every $G_r$: without it the sum of $\Delta_{k_r} G_r$ need not vanish, and the conclusion fails. The identity is needed only where the sums are taken, so state it pointwise in $(n, \mathbf{k})$ rather than as an identity of rational functions.

## Sources

- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§4, the passage from the telescoped identity to a recurrence for the multisum), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §4.5 and §7.1 (summing a telescoped identity over a finitely supported index), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
