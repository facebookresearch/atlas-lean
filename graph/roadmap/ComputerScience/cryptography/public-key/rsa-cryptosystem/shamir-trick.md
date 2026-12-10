# Shamir's trick: a common root from coprime exponents

Let $N > 0$, let $e$ and $f$ be
coprime natural numbers, let $w$ be a unit of $\mathbb{Z}/N\mathbb{Z}$, and let
$y \in \mathbb{Z}/N\mathbb{Z}$ satisfy $w^e = y^f$. Then there are $s \in \mathbb{N}$ and
$t \in \mathbb{Z}$ with $es - ft = 1$, and for all such $s$ and $t$ the element $x = y^s w^{-t}$ of
$\mathbb{Z}/N\mathbb{Z}$ satisfies $x^e = y$; if $y$ is a unit, so is $x$.

## Sources

- D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6, 2023, Section 10.6.2, Theorem 10.6.
