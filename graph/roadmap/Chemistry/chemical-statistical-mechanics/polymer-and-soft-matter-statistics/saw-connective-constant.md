# Hammersley-Morton Existence of the Connective Constant

The number $c_n$ of $n$-step self-avoiding walks on $\mathbb{Z}^d$ is submultiplicative, so the connective constant $\mu=\lim_{n\to\infty}c_n^{1/n}=\inf_{n\ge 1}c_n^{1/n}$ exists; moreover $d\le\mu\le 2d-1$ and $c_n\ge\mu^n$ for every $n\ge 0$.

Let $d\ge 1$. An $n$-step self-avoiding walk is an injective map $\omega:\{0,1,\dots,n\}\to\mathbb{Z}^d$ with $\omega(0)=0$ and $\|\omega(i+1)-\omega(i)\|_1=1$ for $0\le i<n$. Let $c_n$ be the number of such walks, so $c_0=1$ and $c_1=2d$. Then:

1. (Submultiplicativity) $c_{n+m}\le c_n\,c_m$ for all integers $n,m\ge 0$.

2. For every $n\ge 1$,

    $$
    d^{\,n}\le c_n\le 2d\,(2d-1)^{n-1}.
    $$

3. The limit $\mu=\lim_{n\to\infty}c_n^{1/n}$ exists and equals $\inf_{n\ge 1}c_n^{1/n}$; in particular $d\le\mu\le 2d-1$.

4. $c_n\ge\mu^n$ for every $n\ge 0$.

## Context

The connective constant is the exponential growth rate of the number of conformations of a lattice polymer with excluded volume, and it is the starting point of all rigorous self-avoiding-walk theory.

## Depends on

None.

## Proof depends on

None.

## Expansion

Concatenating the first $n$ steps and the translated last $m$ steps of an $(n+m)$-step self-avoiding walk gives an injection into pairs of walks, proving item 1. The lower bound in item 2 counts walks using only positive unit steps, and the upper bound counts walks that never immediately reverse a step. Item 3 is Fekete's lemma applied to the subadditive sequence $a_n=\ln c_n$, and item 4 restates $\mu=\inf_n c_n^{1/n}$ (with $c_0=1$). Prerequisites: Fekete's subadditive lemma and the counting injections.

## Sources

- J. M. Hammersley and K. W. Morton, Poor man's Monte Carlo, J. R. Stat. Soc. B 16 (1954) 23-38, [doi:10.1111/j.2517-6161.1954.tb00145.x](https://doi.org/10.1111/j.2517-6161.1954.tb00145.x)
