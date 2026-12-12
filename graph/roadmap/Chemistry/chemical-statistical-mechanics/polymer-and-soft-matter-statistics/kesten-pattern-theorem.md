# Kesten Pattern Theorem for Self-Avoiding Walks

If a finite walk pattern $P$ can occur arbitrarily often on self-avoiding walks, then for some $a>0$ the walks of length $n$ containing fewer than $an$ copies of $P$ are exponentially rarer than all $n$-step walks; as a corollary $c_{n+2}/c_n\to\mu^2$.

Let $d\ge 2$, let $c_n$ be the number of $n$-step self-avoiding walks on $\mathbb{Z}^d$ starting at the origin, and let $\mu$ be the connective constant. A pattern is a self-avoiding walk $\rho:\{0,\dots,m\}\to\mathbb{Z}^d$ with $\rho(0)=0$. The pattern $P=\rho$ occurs at step $j$ of an $n$-step self-avoiding walk $\omega$ (where $0\le j\le n-m$) if $\omega(j+i)-\omega(j)=\rho(i)$ for all $0\le i\le m$. Call $P$ a proper internal pattern if for every $k\ge 1$ there is a self-avoiding walk on which $P$ occurs at $k$ or more distinct steps. For $a>0$ let $c_n[<an,P]$ be the number of $n$-step self-avoiding walks on which $P$ occurs at fewer than $an$ steps. Then:

1. (Pattern theorem) If $P$ is a proper internal pattern, there exists $a>0$ such that

    $$
    \limsup_{n\to\infty}\big(c_n[<an,P]\big)^{1/n}<\mu .
    $$

    In particular, since $c_n\ge\mu^n$, there are $\delta>0$ and $C<\infty$ with $c_n[<an,P]\le C e^{-\delta n}c_n$ for all $n\ge 1$.

2. (Ratio limit) $\displaystyle\lim_{n\to\infty}\frac{c_{n+2}}{c_n}=\mu^2$.

## Context

The pattern theorem says that every locally admissible conformation appears with positive density in almost all long self-avoiding polymers. It is the main tool for ratio limits and for proving that local polymer statistics are well defined; whether $c_{n+1}/c_n\to\mu$ in low dimensions is still open.

## Depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Proof depends on

- [Hammersley-Morton Existence of the Connective Constant](saw-connective-constant.md)

## Expansion

Kesten's argument inserts copies of $P$ into walks with few occurrences: a walk with fewer than $an$ occurrences has many disjoint locations where a short segment can be replaced by a configuration containing $P$, and a counting argument with a binomial coefficient shows that the walks so produced outnumber the originals by an exponential factor, contradicting $c_n\le\mu^n e^{o(n)}$ unless $c_n[<an,P]$ has strictly smaller growth rate. The ratio limit uses a two-step pattern (a U-shaped turn) whose local modification changes length by two, combined with the pattern theorem to compare $c_{n+2}$ with $\mu^2c_n$ from both sides. Prerequisites: the connective constant and $c_n\ge\mu^n$, the existence of a pattern insertion map with bounded multiplicity, and elementary binomial-entropy estimates.

## Sources

- H. Kesten, On the number of self-avoiding walks, J. Math. Phys. 4 (1963) 960-969, [doi:10.1063/1.1704022](https://doi.org/10.1063/1.1704022)
