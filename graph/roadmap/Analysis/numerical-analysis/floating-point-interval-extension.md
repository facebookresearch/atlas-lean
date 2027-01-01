# Floating-point interval extension

Let $F$ consist of the finite representable real values of a fixed bounded binary floating-point format together with $-\infty$ and $+\infty$. Write $\mathcal I_F$ for the family of sets $[a,b]=\{x\in\mathbb R:a\le x\le b\}$ with $a,b\in F$ and $a\le b$ in the extended real order. Let $n\ge 1$ be an integer, let $D\subseteq\mathbb R^n$, and let $f:D\to\mathbb R$. A floating-point interval extension of $f$ is a partial map $E$ from $\mathcal I_F^n$ to $\mathcal I_F$. Its argument is the ordered tuple $(I_1,\ldots,I_n)$ of intervals, not the set of points $B=I_1\times\cdots\times I_n$: tuples with an empty interval in different places have the same product, but $E$ may be defined at one and not at the other. Whenever $E(I_1,\ldots,I_n)$ is defined, it must contain $\{f(x):x\in B\cap D\}$.

## Depends on

- [Floating-point intervals](floating-point-intervals.md)

## Proof depends on

None.

## Sources

- Sicun Gao, Jeremy Avigad, and Edmund M. Clarke, “δ-Complete Decision Procedures for Satisfiability over the Reals,” LNAI 7364 (2012), author PDF, Section 4.1, Definition 4.2, p. 10, <http://www.cs.cmu.edu/~sicung/papers/cade2012.pdf>.
