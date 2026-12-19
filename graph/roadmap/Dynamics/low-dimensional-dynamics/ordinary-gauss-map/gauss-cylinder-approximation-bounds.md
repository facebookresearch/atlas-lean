# Gauss correlation bounds with cylinder approximation error

**Lemma (explicit form of the approximation step in Paulin, §6.2.3, proof of Lemma 6.11, p. 156; uses Lemma 6.8, p. 155).** Let $X=(0,1)\setminus\mathbb Q$, let $G(x)=1/x-\lfloor 1/x\rfloor$ be the Gauss map on $X$, and let $\mu$ be the Gauss probability with density $1/((1+x)\log 2)$ relative to Lebesgue measure $m$ on $X$. For an integer $k\ge 1$ and $(a_1,\dots,a_k)\in\mathbb Z_{\ge 1}^k$, the corresponding depth-$k$ cylinder is

$$
\{x\in X : \lfloor 1/G^{j-1}(x)\rfloor=a_j \text{ for }1\le j\le k\}.
$$

There are constants $c,C>0$ such that for every $k\ge 1$, every union $A_k$ of depth-$k$ cylinders, all Borel sets $A,B\subseteq X$, and every integer $n\ge k$, writing $\delta=\mu(A\triangle A_k)$ for the mass of the symmetric difference, one has

$$
c\,\mu(A_k)\mu(B)-\delta
\le \mu(A\cap G^{-n}B)
\le C\,\mu(A_k)\mu(B)+\delta.
$$

Here $G^{-n}B$ is the preimage under the $n$th iterate of $G$.

**Proof.** For a depth-$k$ cylinder $J$ and a Borel set $E\subseteq X$, the inverse-branch distortion bounds place $m(J\cap G^{-k}E)$ between $\tfrac12 m(J)m(E)$ and $2m(J)m(E)$. The comparison $m\le (2\log 2)\mu\le 2m$ converts these to the Rényi bounds with constants $c,C$ for $\mu$, as in Lemma 6.8. Apply these bounds to each cylinder in $A_k$ with $E=G^{-(n-k)}B$. Invariance gives $\mu(E)=\mu(B)$, and summing over the disjoint cylinders gives the two bounds for $A_k$. Intersecting $A$ and $A_k$ with the same set $G^{-n}B$ cannot increase the mass of their symmetric difference, so replacing $A_k$ by $A$ changes the intersection mass by at most $\delta$.

## Depends on

- [Inverse intervals and distortion for the Gauss map](inverse-intervals.md)

## Proof depends on

- [The fixed function at unit weights](../../../NumberTheory/continued-fractions-expansions/part-01/gauss-kuzmin-wirsing-operator/is-eigenvalue-one.md) (the invariant Gauss density)

## Sources

- Frédéric Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27 preliminary notes, build of 27 November 2026: Proposition 6.7(1), pp. 154–155 (invariance); Lemma 6.8, p. 155 (Lebesgue comparison and equal-depth bounds); §6.2.3, proof of Lemma 6.11, p. 156 (extension to unions of cylinders and approximation by symmetric difference).
