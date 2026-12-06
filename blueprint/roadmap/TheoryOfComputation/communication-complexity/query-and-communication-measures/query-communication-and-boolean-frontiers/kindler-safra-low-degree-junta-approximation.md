# Kindler–Safra low-degree junta approximation theorem

Every Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ whose Fourier weight above degree $k$ is at most $\varepsilon$ is $O(\varepsilon)$-close to a Boolean function of Fourier degree at most $k$, and hence to a $k \cdot 2^{k-1}$-junta.

## Statement

For every integer $k \ge 1$, there exist constants $C_k, \varepsilon_k > 0$ such that if a Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ satisfies

$$
\mathbf{W}^{> k}[f] = \sum_{|S| > k} \widehat{f}(S)^2 \le \varepsilon
$$

for some $\varepsilon \in (0, \varepsilon_k]$, then there exists a Boolean function $g : \{-1, 1\}^n \to \{-1, 1\}$ of Fourier degree at most $k$ (and therefore depending on at most $k \cdot 2^{k-1}$ coordinates by the Nisan–Szegedy degree-junta theorem) such that

$$
\Pr_{x \sim U_n}[f(x) \ne g(x)] \le C_k \, \varepsilon.
$$

For $k = 1$, this recovers the Friedgut–Kalai–Naor (FKN) theorem that near-linear Boolean functions are $O(\varepsilon)$-close to dictators or constants.

## Expansion

Decompose the Kindler–Safra theorem into four modular steps:

1. *Nisan–Szegedy degree-junta bound*: prove that every Boolean function of exact Fourier degree at most $k$ has at most $k \cdot 2^{k-1}$ relevant variables.
2. *Low-degree rounding*: let $f^{\le k}$ be the degree-$k$ truncation of $f$; prove using Bonami–Beckner hypercontractivity that $\|(f^{\le k})^2 - 1\|_2 = O_k(\sqrt{\varepsilon})$.
3. *Induction on $k$ via random restrictions*: isolate influential variables using Bourgain's / Friedgut's junta machinery and verify that the rounded function $\operatorname{sgn}(f^{\le k})$ has degree at most $k$ once $\varepsilon \le \varepsilon_k$.
4. *Distance bound*: bound $\Pr[f \ne g]$ linearly in $\varepsilon$ using the exact degree-$k$ granularity $2^{1 - k}$ of $\pm 1$-valued Boolean Fourier coefficients.

## Depends on

- [Friedgut–Kalai–Naor (FKN) Theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/fkn-theorem.md)
- [Friedgut's Junta Theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/friedgut-junta-theorem.md)

## Proof depends on

- [Bourgain's Fourier tail bound for low-influence Boolean functions](bourgain-fourier-tail-bound.md)
- [Hypercontractivity Theorem (Bonami–Beckner)](../../../../Probability/concentration-inequalities/bonami-beckner-hypercontractivity/hypercontractivity-theorem.md)
- [Friedgut–Kalai–Naor (FKN) Theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/fkn-theorem.md)
- [Friedgut's Junta Theorem](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/friedgut-junta-theorem.md)

## Background

- [Majority Is Stablest](../../../../Combinatorics/boolean-functions/structure-theorems-for-boolean-functions/majority-is-stablest.md): Invariance-principle counterpart for low-influence functions in hardness of approximation.

## Sources

- G. Kindler, *Property Testing, PCP, and Juntas*, Ph.D. thesis, Tel Aviv University, 2002, Chapter 3, [https://www.cs.huji.ac.il/~gkindler/papers/thesis.pdf](https://www.cs.huji.ac.il/~gkindler/papers/thesis.pdf).
- R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014, [https://doi.org/10.1017/CBO9781139814782](https://doi.org/10.1017/CBO9781139814782).
