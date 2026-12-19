# Extension of constants preserves dynatomic Galois groups and fixed-field genera

**Proposition 2.2 (Krumm).** Let $n\geq 1$ be an integer, let $t$ be an indeterminate, and set $\phi(X)=X^2+t$. With $\phi^{\circ d}$ denoting iteration and $\mu$ the Möbius function, put

$$
\Phi_n(t,X)=\prod_{d\mid n}\bigl(\phi^{\circ d}(X)-X\bigr)^{\mu(n/d)}.
$$

Let $F$ be a field satisfying $\mathbb Q\subseteq F\subseteq\mathbb C$. If $R$ is the set of roots of $\Phi_n$ in a splitting field over $F(t)$, put $N=F(t)(R)$ and $S=\mathbb Q(t)(R)$. Restriction gives an isomorphism

$$
\iota:\operatorname{Gal}(N/F(t))\longrightarrow\operatorname{Gal}(S/\mathbb Q(t)).
$$

For every subgroup $A\leq\operatorname{Gal}(N/F(t))$, the fixed fields $N^A$ and $S^{\iota(A)}$ have the same genus.

## Depends on

- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Proof depends on

- The [faithful action of the Galois group on the roots](../../galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md) identifies the groups over $\mathbb C(t)$, $F(t)$, and $\mathbb Q(t)$ with a chain of subgroups of the permutation group on $R$. The group over $\mathbb Q(t)$ lies in the centralizer of the permutation induced by $\phi$, and the group over $\mathbb C(t)$ equals that centralizer. Thus both inclusions in the chain are equalities (v2, §2, (2.1)–(2.3), pp. 4–5).
- For $V=S^{\iota(A)}$, the proof identifies $N^A$ with the compositum $VF$. Lemma 2.3 gives $\mathbb Q$ as the full constant field of $S$, hence also of $V$. The passage from $V$ to $VF$ is therefore an extension of constants, which preserves genus (v2, §2, Lemma 2.3 and proof of Proposition 2.2, p. 5).

## Sources

- David Krumm, *A finiteness theorem for specializations of dynatomic polynomials*, *Algebra & Number Theory* **13** (2019), no. 4, 963–993. DOI: `10.2140/ant.2019.13.963`. [arXiv:1805.11152v2](https://arxiv.org/pdf/1805.11152v2), §1, (1.1), p. 2; §2, Proposition 2.2, (2.1)–(2.3), and Lemma 2.3, pp. 4–5.
