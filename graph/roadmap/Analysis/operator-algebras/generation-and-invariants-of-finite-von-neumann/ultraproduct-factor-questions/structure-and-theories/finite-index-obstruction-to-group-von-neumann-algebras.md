# A finite-index obstruction to group von Neumann algebras

**Proposition (Ma, Proposition 2.3).** Let $(P,\tau)$ be a II$_1$ factor with normalized trace $\tau$. Suppose that:

1. For every separable von Neumann subalgebra $Q\subseteq P$, the relative commutant $Q'\cap P$ is nonseparable.
2. For every separable abelian von Neumann subalgebra $A\subseteq P$, every normal trace-preserving automorphism $\alpha$ of $A$ has the form $\alpha(x)=uxu^*$ for all $x\in A$, for some unitary $u\in P$.

Then no finite-Jones-index subfactor $N\subseteq P$ is isomorphic to $L(G)$ for any discrete group $G$, where $L(G)$ denotes the group von Neumann algebra.

**Proof outline (Ma, §2, pp. 6–7).** For separable $Q\subseteq N$, let $C=Q'\cap N$ and $D=Q'\cap P$. The trace-preserving expectation from $P$ to $N$ restricts to the expectation from $D$ to $C$. Multiplication therefore embeds the relative tensor product $L^2(D)\otimes_C L^2(N)$ isometrically into $L^2(P)$ as a right $N$-module, where the $L^2$ spaces are taken with respect to the trace. A decomposition of $L^2(D)$ into nonzero projection summands over $C$ induces one with the same projections over $N$. Finite right $N$-dimension forces at most countably many summands, so separability of $C$ would imply separability of $D$. Thus condition 1 passes to $N$.

If $N\cong L(G)$, let $H\leq G$ be countable. Write $C_H(g)=\{h\in H:hg=gh\}$ for the centralizer of $g\in G$ in $H$. The virtual centralizer is $\mathrm{v}C_G(H)=\{g\in G:[H:C_H(g)]<\infty\}$, where the bracket denotes subgroup index (Ma, §2, pp. 2–3). The nonseparable algebra $L(H)'\cap L(G)$ is contained in $L(\mathrm{v}C_G(H))$: Fourier coefficients of a commuting element are constant on $H$-conjugacy orbits and vanish on infinite ones. Hence the virtual centralizer is uncountable for every countable $H$, and Lemma 2.1 gives an infinite abelian subgroup. On the other hand, for $A\subseteq N$ as in condition 2, let $u\in P$ implement $\alpha$. Some positive power $u^k$ has nonzero expectation onto $N$, since otherwise the powers of $u$ would give infinitely many mutually orthogonal copies of $L^2(N)$ in $L^2(P)$. The expectation of $u^k$ is a nonzero intertwiner for $\alpha^k$ by bimodularity. Lemma 2.2 therefore says every abelian subgroup of $G$ is finite, a contradiction.

## Depends on

None.

## Proof depends on

- [Uncountable virtual centralizers force an infinite abelian subgroup](uncountable-virtual-centralizers-force-an-infinite-abelian-subgroup.md)
- [Abelian automorphism intertwiners force finite abelian subgroups](abelian-automorphism-intertwiners-force-finite-abelian-subgroups.md)

## Sources

- M. Ma, [The ultrapower $\mathcal R^\omega$ is not a group factor](https://arxiv.org/pdf/2611.04926v1), arXiv:2611.04926v1, §2, centralizer and virtual centralizer definitions (pp. 2–3), relative commutant inclusion preceding Proposition 2.3 (pp. 5–6), and Proposition 2.3 (pp. 6–7).
