# Shifted valuation tests for factors of a binomial polynomial power

For an integer $n\ge1$, a prime $p\le n$, a vector $w\in\mathbb Q^n$ indexed from $1$
and an integer $0\le t\le n$, put

$$
S_p(w,t)=\sum_{j=1}^n w_j v_p(j+t),
$$

where $v_p(b)$ is the exponent of $p$ in the positive integer $b$. Call $t$ admissible
for $p$ if $p\nmid\binom{n+t}{n}$.

Let $m\ge1$ be an integer and $F,G\in\mathbb Q[x]$ be integer-valued on $\mathbb Z$ with
$FG=\binom{x}{n}^{m}$. Write $u_j$ for the multiplicity of the factor $x-n+j$ in $F$,
allowing zero. Then for every admissible $t$,

$$
S_p(u,t)=S_p(u,0).
$$

More explicitly, write $n=qp+r$ with $0\le r < p$. Every integer $0\le t\le p-1-r$ is
admissible, and for these shifts and any $w\in\mathbb Q^n$,

$$
S_p(w,t)=\sum_{\ell=1}^q \bigl(1+v_p(\ell)\bigr) w_{\ell p-t}.
$$

When $n=1$ there is no prime to test.

## Depends on

- [Normalized complementary factors](normalized-factors.md)
- [The maximal power dividing a natural number](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/the-p-adic-valuation-on-natural-numbers/the-maximal-power-dividing-a-natural-number.md), for $v_p$ on positive integers.

## Proof depends on

- [Valuation of a finite product of nonzero rationals](../../../../NumberTheory/p-adic-numbers/p-adic-valuations-norms-and-completion/padic-val-rat-finset-prod.md)

## Expansion

Distinguish the valuation of a complementary factor at an admissible point from the
positions of the multiples of $p$ on the indicated range of shifts.

## Sources

The tests are derived here from the [normalized factors](normalized-factors.md). The
choice of shifts is part of this statement.
