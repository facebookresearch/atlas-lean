# Eigenvalue of the transposition class sum on Specht modules via Jucys–Murphy elements

In the center $Z(\mathbb{C}[S_d])$ of the symmetric group algebra, the conjugacy-class sum of transpositions $C_{(2,1^{d-2})} = \sum_{k=1}^d J_k$ acts on every irreducible Specht module $V_\lambda$ ($\lambda \vdash d$) by the content-sum scalar $f_2(\lambda) = \frac{1}{2}\sum_i \lambda_i(\lambda_i - 2i + 1)$.

For each partition $\mu \vdash d$, let $C_\mu = \sum_{w \in \mathcal{C}_\mu} w \in Z(\mathbb{C}[S_d])$ be the sum of all permutations of cycle type $\mu$, where $|\mathcal{C}_\mu| = \frac{d!}{z_\mu}$ and $z_\mu = \prod_{k \ge 1} k^{m_k(\mu)} m_k(\mu)!$. For $1 \le k \le d$, the **$k$-th Jucys–Murphy element** in $\mathbb{C}[S_d]$ is

$$J_k := \sum_{1 \le i < k} (i\ k) \qquad (J_1 = 0).$$

**Theorem (Jucys; Murphy; Okounkov–Vershik).** The elements $J_1, \dots, J_d$ pairwise commute, their symmetric polynomials generate $Z(\mathbb{C}[S_d])$, and their sum equals $C_{(2, 1^{d-2})}$. On every irreducible complex representation $V_\lambda$ indexed by $\lambda = (\lambda_1 \ge \lambda_2 \ge \dots) \vdash d$ (of dimension $\dim V_\lambda = f^\lambda = \frac{d!}{\prod_{u \in \lambda} h(u)}$):

1. the Gelfand–Tsetlin basis indexed by standard Young tableaux $T$ of shape $\lambda$ simultaneously diagonalizes $J_1, \dots, J_d$, with $J_k$ acting by the **content** $c(u) = j - i$ of the cell $u = (i, j) \in \lambda$ holding $k$ in $T$;
2. consequently, the transposition class sum $C_{(2,1^{d-2})}$ acts on $V_\lambda$ by the scalar

$$f_2(\lambda) := \frac{|\mathcal{C}_{(2,1^{d-2})}| \, \chi^\lambda(2, 1^{d-2})}{\dim V_\lambda} = \sum_{(i, j) \in \lambda} (j - i) = \frac{1}{2} \sum_{i \ge 1} \lambda_i(\lambda_i - 2i + 1).$$

## Expansion

Statement prerequisites:

- [Number of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md)
- [Hook length formula](../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count-mul-prod-hook-length.md)

Proof prerequisites:

- [Number of irreducible characters](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/card-irr-characters-eq-card-conj-classes.md)
- [Irreducible characters are linearly independent](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/linear-independent-irr-characters.md)
- [Irreducible characters span the class functions](../../../../GroupTheory/characters-of-finite-groups/irreducible-characters-and-class-functions/mem-span-irr-characters-of-is-class-func.md)
- [Hook length formula](../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count-mul-prod-hook-length.md)

## Sources

- A. Okounkov and A. Vershik, *A new approach to representation theory of symmetric groups*, Selecta Math. (N.S.) 2 (1996), §2–§4, pp. 581–605, [https://doi.org/10.1007/BF02433451](https://doi.org/10.1007/BF02433451).
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press, 1995, Chapter I, §7, Example 7, pp. 114–118.
- S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Springer, 2004, Appendix A, §A.2, pp. 387–398, [https://doi.org/10.1007/978-3-540-38361-1](https://doi.org/10.1007/978-3-540-38361-1).
