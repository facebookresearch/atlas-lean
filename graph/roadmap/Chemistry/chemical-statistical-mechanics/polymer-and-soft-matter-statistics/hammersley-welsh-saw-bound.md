# Hammersley-Welsh Bound on Self-Avoiding Walks

For self-avoiding walks on $\mathbb{Z}^d$ with $d\ge 2$ there is a constant $K$ such that $c_n\le\mu^n e^{K\sqrt{n}}$ for all $n\ge 1$; the number $b_n$ of $n$-step bridges satisfies $b_n\le\mu^n$ and $\lim_{n\to\infty}b_n^{1/n}=\mu$.

Let $d\ge 2$, let $c_n$ be the number of $n$-step self-avoiding walks on $\mathbb{Z}^d$ starting at the origin, and let $\mu$ be their connective constant. For $n\ge 1$, an $n$-step bridge is a self-avoiding walk $\omega$ with

$$
\omega_1(0)<\omega_1(i)\le\omega_1(n)\qquad (1\le i\le n),
$$

where $\omega_1$ denotes the first coordinate; let $b_n$ be the number of $n$-step bridges and set $b_0=1$. Then:

1. $b_{n+m}\ge b_n b_m$ for all $n,m\ge 0$; hence $\mu_b=\lim_{n\to\infty}b_n^{1/n}$ exists, equals $\sup_{n\ge 1}b_n^{1/n}$, and $b_n\le\mu_b^{\,n}$ for all $n\ge 0$.

2. $\mu_b=\mu$; in particular $b_n\le\mu^n$ for all $n\ge 0$.

3. There is a constant $K=K(d)<\infty$ such that

$$
c_n\le\mu^n\exp\big(K\sqrt{n}\big)\qquad\text{for all } n\ge 1 .
$$

## Context

The bound shows that the subexponential correction to the number of polymer conformations is at most $e^{O(\sqrt{n})}$ in every dimension, the best general bound for decades. The bridge decomposition behind it is a central tool in self-avoiding-walk theory.

## Depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Proof depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Expansion

Concatenation of bridges is again a bridge, giving supermultiplicativity and, by Fekete's lemma, item 1. The key step decomposes every self-avoiding walk into a sequence of half-space walks and then bridges whose spans form a strictly decreasing sequence; reflecting pieces yields an injection showing $c_n\le e^{K'\sqrt{n}}\,b_{n+1}$, where the factor comes from the number of partitions of an integer at most $n$ into distinct parts, bounded by the Hardy-Ramanujan estimate $\exp(\pi\sqrt{n/3})$ up to polynomial factors. Combining with $b_{n+1}\le\mu_b^{n+1}\le\mu^{n+1}$ gives item 3 and, letting $n\to\infty$, $\mu\le\mu_b$; the reverse inequality is $b_n\le c_n$, giving item 2. Prerequisites: the half-space and bridge decomposition injection and an explicit subexponential bound on partitions into distinct parts.

## Sources

- J. M. Hammersley and D. J. A. Welsh, Further results on the rate of convergence to the connective constant of the hypercubical lattice, Q. J. Math. 13 (1962) 108-110, [doi:10.1093/qmath/13.1.108](https://doi.org/10.1093/qmath/13.1.108)
