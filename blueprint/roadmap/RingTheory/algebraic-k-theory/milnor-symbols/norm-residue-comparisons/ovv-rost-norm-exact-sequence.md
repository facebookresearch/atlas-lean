# The Rost norm sequence of OVV

Let $F$ be a field of characteristic zero, let $Q_\alpha$ be the small Pfister
quadric of a symbol $\alpha$ of length $n\ge 2$, and put
$\mathcal X_\alpha=\check C(Q_\alpha)$. Write $Q_{\alpha,(0)}$ for the set of all
closed points of $Q_\alpha$. For $i\ge 0$ there is an exact sequence

$$
\bigoplus_{x\in Q_{\alpha,(0)}} K_i^M(\kappa(x))/2
\xrightarrow{\;\sum_x N_{\kappa(x)/F}\;} K_i^M(F)/2
\longrightarrow H^{i+2^n-1,\,i+2^{n-1}-1}(\mathcal X_\alpha,\mathbb Z/2)
\longrightarrow 0.
$$

Under the motivic diagonal identification, the second map pulls back to
$\mathcal X_\alpha$ and takes the product with the Rost connecting class
$\mu\in H^{2^n-1,\,2^{n-1}-1}(\mathcal X_\alpha,\mathbb Z/2)$.

## Proof sketch

The Rost-motive triangle gives the connecting-class sequence. The Čech diagonal
identifies the product giving its connecting map. The Rost summand is a
summand of the motive of the quadric of dimension $2^{n-1}-1$; the resulting
vanishing of its motivic cohomology in bidegree $(i+2^n-1,i+2^{n-1}-1)$ makes the
connecting map surjective, with kernel the fundamental-cycle image. In top codimension of the
quadric, the Gersten cokernel is computed by the differential from
$K_{i+1}^M(\kappa(y))/2$ at dimension-one points $y$ to $K_i^M(\kappa(x))/2$ at
closed points $x$. The fundamental-cycle map sends a closed-point class to
its field transfer, giving the first map on this direct sum.

## Depends on

- [The norm-quadric Rost-motive triangle](../../../../AlgebraicGeometry/motivic-homotopy-theory/norm-residue-proof/mod-two/norm-quadric-motive-triangle.md)
- [Čech simplicial schemes](../../../../AlgebraicGeometry/motivic-homotopy-theory/norm-residue-proof/rost-varieties/cech-simplicial-scheme.md)
- [Transfers in Milnor K-theory](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-transfer.md)
- [Milnor K-theory is the integral motivic diagonal](../symbols-and-relations/milnor-symbols-and-steinberg-relations/milnor-k-motivic-diagonal-comparison.md)

## Proof depends on

- [Gersten resolution of the Milnor cohomology sheaf in characteristic zero](milnor-k-sheaf-gersten-char-zero.md)
- [The Čech motive is idempotent](../../../../AlgebraicGeometry/motivic-homotopy-theory/norm-residue-proof/rost-varieties/cech-motive-idempotence.md)

## Sources

- D. Orlov, A. Vishik, and V. Voevodsky, *An exact sequence for* $K_*^M/2$ *with applications to quadratic forms*, Annals of Mathematics 165 (2007), 1–13 — [published edition](https://annals.math.princeton.edu/wp-content/uploads/annals-v165-n1-p01.pdf), Proposition 2.5, pp. 4–5, sequences (8)–(11) and the top Gersten calculation.
