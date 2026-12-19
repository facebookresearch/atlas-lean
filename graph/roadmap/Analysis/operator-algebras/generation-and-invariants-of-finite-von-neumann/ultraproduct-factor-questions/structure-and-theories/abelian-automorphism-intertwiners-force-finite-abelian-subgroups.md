# Abelian automorphism intertwiners force finite abelian subgroups

**Lemma (Ma, Lemma 2.2).** Let $G$ be a discrete group and give its group von Neumann algebra $L(G)$ the canonical trace. Suppose that for every separable abelian von Neumann subalgebra $A\subseteq L(G)$ and every normal trace-preserving automorphism $\alpha$ of $A$, there exist an integer $k\geq 1$ and a nonzero $v\in L(G)$ such that $\alpha^k(x)v=vx$ for all $x\in A$. Then every abelian subgroup of $G$ is finite.

**Proof outline (Ma, Lemma 2.2, pp. 4–5).** For a countable abelian subgroup $H\leq G$, a character $\chi:H\to\mathbb T$ into the unit circle acts on $L(H)$ by multiplying each canonical group unitary $u_h$ by $\chi(h)$. A nonzero Fourier coefficient of an intertwiner at $s\in G$ then forces the $H$-conjugacy orbit of $s$ to be finite: the coefficients on that orbit all have the same nonzero modulus, and the coefficients are square summable. The character $\chi^k$ is constant on cosets of the stabilizer of $s$ in $H$, so both $\chi^k$ and $\chi$ have finite image. Baire category and compactness of the character group give a common finite exponent for its characters and hence for $H$. In particular, applying this to cyclic subgroups shows that $G$ is torsion.

If $H$ were infinite, its finite exponent would give a subgroup $E\cong\bigoplus_{j\in\mathbb Z}\mathbb Z/p\mathbb Z$ for some prime $p$. Apply the hypothesis to the automorphism induced by the bilateral shift on $E$, writing $\beta$ for the resulting positive power of the shift on $E$. A nonzero intertwiner coefficient at $s$ forces the twisted orbit $\{\beta(h)sh^{-1}:h\in E\}$ to be finite by square summability. Its stabilizer $K=\{h\in E:\beta(h)s=sh\}$ has finite index. If $s$ has order $r$, then $\beta^r$ fixes the intersection of the subgroups $\beta^{-j}(K)$ for $0\leq j<r$, pointwise: on this intersection one can apply conjugation by $s$ at each of the $r$ steps. The intersection has finite index in $E$, but a nonzero power of the bilateral shift fixes only the identity. This is impossible for infinite $E$. Every infinite abelian group contains a countably infinite subgroup, so the countable case suffices.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Ma, [The ultrapower $\mathcal R^\omega$ is not a group factor](https://arxiv.org/pdf/2611.04926v1), arXiv:2611.04926v1, §2, Fourier expansion preceding Lemma 2.2 and Lemma 2.2 (pp. 4–5).
