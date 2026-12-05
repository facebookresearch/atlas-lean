# A finite Shafarevich–Tate group of an elliptic curve has square order

If the Shafarevich–Tate group $\text{Ш}(E/K)$ of an elliptic curve over a number field is finite, then its order is a perfect square.

Let $K$ be a number field and let $E$ be an elliptic curve over $K$. If the Shafarevich–Tate group $\text{Ш}(E/K)$ is finite, then there exists a positive integer $m$ such that

$$
\bigl|\text{Ш}(E/K)\bigr| = m^2.
$$

## Proof sketch

Cassels's pairing $\langle \cdot, \cdot \rangle$ on $\text{Ш}(E/K) \times \text{Ш}(E/K)$ with values in $\mathbb{Q}/\mathbb{Z}$ is biadditive, alternating ($\langle x, x \rangle = 0$ for all $x$), and has kernel equal to the maximal divisible subgroup of $\text{Ш}(E/K)$. Because $\text{Ш}(E/K)$ is finite, its maximal divisible subgroup is trivial, so the pairing is nondegenerate. Every finite abelian group $G$ admitting a nondegenerate alternating pairing $G \times G \to \mathbb{Q}/\mathbb{Z}$ has square order: if $G \ne 0$, pick an element $a \in G$ of maximal order $d$ and $b \in G$ with $\langle a, b \rangle$ of order $d$; then $H = \langle a, b \rangle \cong (\mathbb{Z}/d\mathbb{Z})^2$ has square order $d^2$, $G = H \oplus H^\perp$ with the pairing nondegenerate and alternating on $H^\perp$, and induction on $|G|$ completes the proof.

## Depends on

- [The Shafarevich–Tate group of an elliptic curve over a number field](../../cassels-tate-pairing/elliptic-tate-shafarevich.md), for the Shafarevich–Tate group $\text{Ш}(E/K)$
- [Cassels' pairing on the Shafarevich–Tate group of an elliptic curve](../../cassels-tate-pairing/cassels-tate-pairing.md), for Cassels's alternating pairing on $\text{Ш}(E/K)$

## Proof depends on

- [Cassels' pairing on the Shafarevich–Tate group of an elliptic curve](../../cassels-tate-pairing/cassels-tate-pairing.md), for nondegeneracy modulo the maximal divisible subgroup
- [The Cassels–Tate pairing is alternating for a polarization coming from a line bundle](../../cassels-tate-pairing/alternating-property-of-the-cassels-tate-pairing.md), for the alternating property $\langle x, x \rangle = 0$

## Sources

- Joseph H. Silverman, [*The Arithmetic of Elliptic Curves*](https://doi.org/10.1007/978-0-387-09494-6), 2nd ed., GTM 106, Springer, 2009, Chapter X, §4, Theorem X.4.14, p. 341.
- J. W. S. Cassels, [*Arithmetic on curves of genus 1. IV. Proof of the Hauptvermutung*](https://doi.org/10.1515/crll.1962.211.95), J. Reine Angew. Math. 211 (1962), 95–112.
