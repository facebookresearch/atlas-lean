# Quillen geometric presentation over an arbitrary field

Let $R$ be a smooth finite-type domain of pure dimension $r\ge 1$ over any
field $k$, let $t\in R$ be a nonzero nonunit Cartier element, and let $T$ be a
finite set of primes of $R$. There are algebraically independent elements
$x_1,\ldots,x_{r-1}\in R$ such that for $B=k[x_1,\ldots,x_{r-1}]\subset R$, the
algebra $R/tR$ is finite over $B$, and $R$ is smooth of relative dimension one
over $B$ at every point of $T$.

## Proof sketch

Enlarge the chosen points to a finite set of closed points. Choose a finite
$k$-subspace $V\subset R$ that generates $R$ as an algebra and surjects onto
$\prod_{\mathfrak m}R/\mathfrak m^2$ for these maximal ideals. Give $R/tR$ the
filtration by degree in $V$. Its associated graded ring has dimension $r-1$,
by the projective closure and the divisor at infinity. Choose homogeneous
normalization parameters $z_1,\ldots,z_{r-1}$ in degrees at least two, and
lifts $x'_1,\ldots,x'_{r-1}$ to $R$ of the corresponding filtration degrees.

At each chosen maximal ideal, choose $r-1$ elements whose differentials are
independent in $\Omega_{R/k}\otimes_R\kappa(\mathfrak m)$. The surjection from
$V$ to the product of the first-order neighborhoods lets us perturb each
$x'_i$ by an element of $V$ to match those choices modulo $\mathfrak m^2$.
The resulting $x_i$ have independent differentials there, giving relative
smoothness of dimension one, and hence also at the original primes. The
perturbations do not change the initial forms $z_i$. Algebraic independence
of the initial forms gives algebraic independence of the $x_i$, and lifting
a finite set of graded module generators gives finiteness of $R/tR$ over $B$.

## Depends on

None.

## Proof depends on

- [Homogeneous normalization for a standard graded finite algebra](../../../../RingTheory/integral-extensions/homogeneous-noether-normalization.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), Lemma 5.12 and proof, printed pp. 133–134 (PDF pp. 49–50).
