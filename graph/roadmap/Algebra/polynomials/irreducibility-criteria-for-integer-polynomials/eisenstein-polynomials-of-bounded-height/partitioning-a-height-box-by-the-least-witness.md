# Partitioning a height box by the least witness

Let $d,H\ge1$ be integers, $I_H=\{-H,\ldots,H\}$ and $T\subseteq I_H\setminus\{0\}$.
Write $B=\mathcal B_d(H;T)$ for the box with leading coefficient in $T$ and lower
coefficients in $I_H$. Then $\# B=\# T\,(2H+1)^d$. For every $f\in B$ and every
$p\in W(f)$ one has $2\le p\le |f(0)|\le H$.

For each prime $p\le H$ put $B_p=\{f\in B:p\in W(f),\ W(f)\cap\{1,\ldots,p-1\}=\varnothing\}$.
Then

$$
\{f\in B:W(f)\ne\varnothing\}=\bigsqcup_{p\le H,\ p\text{ prime}} B_p.
$$

In particular the qualifying set is empty when $H=1$.

## Depends on

- [A height box with prescribed leading coefficients](height-box-with-prescribed-leading-coefficients.md)
- [The prime witness set of an integer polynomial](prime-witness-set-of-an-integer-polynomial.md)

## Proof depends on

- [Number of default-padded finite tuples](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-pi-finset-on.md): allow a choice at every index, using $T$ at the last one.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md): coefficient tuples with nonzero last entry represent distinct polynomials of the stated degree.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md): every positive prime is at least two.

## Expansion

Check why the square test excludes $f(0)=0$. Test the distinction between membership
and multiplicity on $X^2+6$ at height six.

## Sources

Derived by counting coefficient tuples and ordering the possible prime witnesses.
