# Coefficients of a rational function as a sum over its poles

Let $N,D\in\mathbb C[z]$ be coprime polynomials with $D(0)\ne 0$, let $F(z)=N(z)/D(z)$ wherever $D(z)\ne 0$, let $A$ be the finite set of distinct roots of $D$, each of them nonzero, and for $\alpha\in A$ let $m_\alpha\ge 1$ be its multiplicity. Let $Q\in\mathbb C[z]$ and $c_{\alpha,j}\in\mathbb C$, for $\alpha\in A$ and $1\le j\le m_\alpha$, satisfy $c_{\alpha,m_\alpha}\ne 0$ for every $\alpha\in A$ and

$$F(z)=Q(z)+\sum_{\alpha\in A}\sum_{j=1}^{m_\alpha}c_{\alpha,j}\Bigl(1-\frac{z}{\alpha}\Bigr)^{-j}\qquad(z\in\mathbb C\setminus A),$$

as the [decomposition of a complex rational function at its poles](rational-pole-decomposition.md) provides. The function $F$ is holomorphic on the disc $|z|<r$, where $r$ is the least modulus of a point of $A$ ($r=\infty$ when $A$ is empty); write $[z^n]F$ for its $n$-th Taylor coefficient at $0$, and $[z^n]Q$ for the coefficient of $z^n$ in $Q$. For $\alpha\in A$ let $P_\alpha\in\mathbb C[x]$ be

$$P_\alpha(x)=\sum_{j=1}^{m_\alpha}c_{\alpha,j}\binom{x+j-1}{j-1},\qquad \binom{x+j-1}{j-1}=\frac{(x+1)(x+2)\cdots(x+j-1)}{(j-1)!},$$

so that the $j=1$ term is $c_{\alpha,1}$ and $P_\alpha(n)=\sum_{j=1}^{m_\alpha}c_{\alpha,j}\binom{n+j-1}{j-1}$ for every integer $n\ge 0$. Then for every $n\ge 0$

$$[z^n]F=[z^n]Q+\sum_{\alpha\in A}\alpha^{-n}P_\alpha(n),$$

and each $P_\alpha$ has degree exactly $m_\alpha-1$. In particular $[z^n]F=\sum_{\alpha\in A}\alpha^{-n}P_\alpha(n)$ for every $n>\deg Q$, and for every $n\ge 0$ when $Q=0$. If $D$ has no roots, the sum over $A$ is empty and $[z^n]F=[z^n]Q$ for every $n$.

## Expansion

On $|z|<r$ the identity above is an equality of holomorphic functions, so Taylor coefficients at $0$ can be taken term by term, using the [coefficients of a negative power of $1-z/\alpha$](inverse-linear-power-coefficients.md) for each pole term. The polynomial $\binom{x+j-1}{j-1}$ has degree $j-1$ and leading coefficient $1/(j-1)!$, so the term $j=m_\alpha$ is the only one of degree $m_\alpha-1$ in $P_\alpha$, and $c_{\alpha,m_\alpha}\ne 0$ gives the exact degree.

## Depends on

- [Decomposition of a complex rational function at its poles](rational-pole-decomposition.md)

## Proof depends on

- [Coefficients of a negative power of $1-z/\alpha$](inverse-linear-power-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.5.1, Theorem IV.9, equation (28) and its proof, p. 256](https://ac.cs.princeton.edu/home/AC.pdf).
- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.1, equation (3.2), and Proposition 3.1 with its proof, p. 77](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
