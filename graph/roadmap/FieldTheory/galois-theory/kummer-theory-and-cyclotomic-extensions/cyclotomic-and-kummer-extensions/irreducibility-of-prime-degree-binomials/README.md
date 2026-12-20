# Irreducibility of prime-degree binomials

Let $K$ be a field, $p$ a prime natural number, and $a\in K$. The polynomial $X^p-a\in K[X]$ is irreducible if and only if $b^p\ne a$ for every $b\in K$. No restriction is imposed on the characteristic of $K$.

## Idea

If $a=b^p$ with $b\in K$, then $X-b$ divides $X^p-a$. Conversely, suppose $X^p-a$ had an irreducible factor $g$ of degree $d$ with $0<d<p$, and let $r$ be a root of $g$ in $K[X]/(g)$. Taking norms down to $K$ in $r^p=a$ gives $N(r)^p=a^d$. Since $p$ is prime, $d$ is prime to $p$, and this forces $a$ to be a $p$-th power. For composite exponents the criterion fails: $X^4+4=(X^2-2X+2)(X^2+2X+2)$ over $\mathbb{Q}$, although $-4$ is not a fourth power.

## Statements

- [A prime-degree binomial has no proper factor exactly when it has no root](a-prime-degree-binomial-has-no-proper-factor-exa.md) — `irreducible_X_pow_sub_C_iff_of_prime`.
