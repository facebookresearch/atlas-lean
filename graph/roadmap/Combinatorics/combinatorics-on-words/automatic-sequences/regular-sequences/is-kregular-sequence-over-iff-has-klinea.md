# $k$-regularity over a field is having a linear representation

Let $K$ be a field, $k$
a natural number and $f : \mathbb{N} \to K$ a sequence. Then $f$ is $k$-regular over $K$ if and
only if $k \ge 2$ and there are a natural number $r$, a $1 \times r$ row vector $v$, an
$r \times 1$ column vector $w$ and $r \times r$ matrices $M_0, \dots, M_{k-1}$ over $K$ such
that $f(n) = v M_{n_0} M_{n_1} \cdots M_{n_{s-1}} w$ for every natural number $n$, where
$n_{s-1} \cdots n_1 n_0$ is the standard base-$k$ expansion of $n$, without leading zeros; for
$n = 0$ the expansion is empty and the product of matrices is the identity matrix.

## Sources

- Daniel Krenn and Jeffrey Shallit, *Decidability and $k$-regular sequences*, Theoretical Computer Science 907 (2022), 34–44, Section 1.4, which recalls linear representations from Theorem 2.2 of Allouche and Shallit, *The ring of $k$-regular sequences* (1992).
