# Coefficient gaps bound intersections of subspaces of unequal dimensions

**Lemma (Ben-Sasson et al., §II, Lemma 4, unequal-dimension case).** Let $q$ be a prime power, and let $V$ and $U$ be $\mathbb F_q$-subspaces of $\mathbb F_{q^n}$ of dimensions $a$ and $b$, respectively, with $2<a<b<n$. For $W=U,V$, let $g_W$ be the coefficient gap of $W$: its dimension minus the largest index $j$ for which $X^{q^j}$ occurs with nonzero coefficient below the leading term of $P_W(X)=\prod_{w\in W}(X-w)$. Then

$$\dim_{\mathbb F_q}(U\cap V)\le b-\min(g_U,g_V).$$

**Proof.** Raise $P_V$ to the ordinary power $q^{b-a}$ so that its leading term agrees with that of $P_U$. In $Q=P_U-P_V^{q^{b-a}}$ the leading terms cancel. The two polynomials have different root sets, so $Q$ is nonzero. Below the leading term, the highest index in $P_U$ is $b-g_U$, and raising $P_V$ to the power $q^{b-a}$ shifts its highest nonleading index from $a-g_V$ to $b-g_V$. Thus $\deg Q\le q^{b-\min(g_U,g_V)}$.

Raising $P_V$ to that power leaves its roots unchanged. Since $P_U$ has simple roots, the monic greatest common divisor of $P_U$ and $P_V^{q^{b-a}}$ has precisely the elements of $U\cap V$ as simple roots. Its degree is therefore $q^{\dim_{\mathbb F_q}(U\cap V)}$. It divides $Q$, so comparing degrees gives the claimed bound.

## Depends on

- [The gap between the two highest nonzero Frobenius exponents](coefficient-gap.md)
- [The monic polynomial attached to a finite-field subspace](root-product.md)
- [Splitting with simple roots characterizes subspace polynomials](simple-splitting.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Definition 2, p. 3, and Definition 3 and Lemma 4, p. 4.
