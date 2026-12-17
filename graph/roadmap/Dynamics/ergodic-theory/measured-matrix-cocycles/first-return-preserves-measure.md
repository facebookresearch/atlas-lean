# The first-return map preserves the section probability

Let $T:X\to X$ be measurable on a probability space $(X,\mathcal B,\mu)$ and satisfy $\mu(T^{-1}B)=\mu(B)$ for every $B\in\mathcal B$. Fix $A\in\mathcal B$ with $\mu(A)>0$. Equip $A$ with the trace sigma-algebra $\mathcal B_A=\{A\cap B:B\in\mathcal B\}$ and the probability $\mu_A(B)=\mu(B)/\mu(A)$ for $B\in\mathcal B_A$. For $x\in X$ let $r(x)$ be the least positive integer $n$ with $T^n x\in A$, or $+\infty$ if there is no such integer. The first-return map $I:A\to A$ sends $x$ to $T^{r(x)}x$ when $r(x)<\infty$ and to $x$ otherwise. It is measurable and satisfies $\mu_A(I^{-1}B)=\mu_A(B)$ for every $B\in\mathcal B_A$.

## Depends on

None.

## Proof depends on

- [Poincaré recurrence theorem](../ae-frequently-mem-of-mem.md)

## Sources

- Frédéric Paulin, Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables, Université Paris-Saclay master’s course, preliminary 2026–27 version, Exercise E.17(1), p. 68, and solution, p. 74; https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf
