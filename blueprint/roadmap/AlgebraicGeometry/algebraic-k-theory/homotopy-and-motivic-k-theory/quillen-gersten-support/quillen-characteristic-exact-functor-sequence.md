# The characteristic exact-functor sequence

In Quillen’s presentation set $B=R/tR$ and
$C=R\otimes_{k[x_1,\ldots,x_{r-1}]} B$. Let $f\in R$ be such that $C_f$ is
flat over $B$ and $I_f=\ker(C_f\to B_f)$ is isomorphic to $C_f$ as a
$C_f$-module. For every coherent $B$-module $M$ there is a natural exact
sequence of $R_f$-modules

$$
0\longrightarrow I_f\otimes_B M\longrightarrow C_f\otimes_B M
\longrightarrow M_f\longrightarrow 0.
$$

The maps are induced by the inclusion and by the multiplication map
$C_f\to B_f$, using $B_f\otimes_B M\cong M_f$. The first two exact functors
are naturally isomorphic after choosing a generator giving the stated
isomorphism $C_f\cong I_f$.

## Proof sketch

Tensor $0\to I_f\to C_f\to B_f\to 0$ over $B$. The quotient $B_f$ is a
localization of $B$ and is flat over $B$, so tensoring preserves the short
exact sequence. Both $C_f$ and $I_f$ are flat over $B$, the latter by the
chosen isomorphism, so the first two tensor functors are exact. The chosen
$C_f$-module isomorphism induces their natural isomorphism.

## Depends on

- [Quillen geometric presentation over an arbitrary field](quillen-geometric-presentation-lemma.md)

## Proof depends on

- [Tensoring with a flat module preserves exactness](../../../../RingTheory/modules/tensor-with-a-flat-module-preserves-exactness.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Theorem 5.11, proof: the displayed sequence $(*)$, p. 134 (PDF p. 50); Quillen writes $B'$ and $R'$ for $B$ and $C$ here.
- C. Weibel, *The K-book*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter V, Proposition 9.6.1.
