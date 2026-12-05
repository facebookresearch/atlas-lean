# Division by a unit integer in a formal group

Let $R$ be a commutative ring, $F$ a one-dimensional commutative formal group
law over $R$, and $q\geq1$ an integer whose image in $R$ is a unit.
The integer series $[q]_F(x)$ has a unique compositional inverse
$[1/q]_F(x)\in xR[[x]]$. This inverse is a homomorphism of $F$ and its linear
coefficient is $q^{-1}$.

## Proof sketch

Associativity and commutativity of $F$ show that $[q]_F$ is a homomorphism,
with constant coefficient zero and linear coefficient $q$. To construct an
inverse $b_1x+b_2x^2+\cdots$, first set $b_1=q^{-1}$. In degree $n>1$, the
equation $[q]_F(b(x))=x$ is $qb_n$ plus an expression in the already chosen
coefficients, so it uniquely determines $b_n$ in $R$. Applying the same
recursion on the other side and composing shows that this is also a left
inverse. Apply the inverse to the homomorphism identity for $[q]_F$ to get
the homomorphism identity for $[1/q]_F$.

## Depends on

- [Commutativity of a formal group law](../../../../../../RingTheory/formal-power-series/commutative-formal-group-law.md)

## Sources

- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea, 2004, Proposition A2.1.20 and its inverse-series construction, p. 347.
