# Bounded solutions on the whole line of the forced equation along a saddle loop

Let $\gamma$, $f$, $p$, $a=\gamma(0)$ and $A(s)=Df(\gamma(s))$ be as on the page [Bounded solutions on a half-line of the linear equation along a saddle loop](bounded-solutions-on-a-half-line-along-a-saddle-loop.md). Write $u\wedge v=u_1v_2-u_2v_1$ and $w(s)=\exp\bigl(-\int_0^s\operatorname{div}f(\gamma(r))\,dr\bigr)$. Let $b:\mathbb R\to\mathbb R^2$ be continuous and bounded, and let $\xi^+$ on $[0,\infty)$ and $\xi^-$ on $(-\infty,0]$ be bounded solutions of $\xi'=A(s)\xi+b(s)$ with $f(a)\cdot\xi^\pm(0)=0$. Put

$$
I(b)=\int_{-\infty}^{\infty}w(s)\,f(\gamma(s))\wedge b(s)\,ds .
$$

1. The integral converges absolutely, and $f(a)\wedge\bigl(\xi^-(0)-\xi^+(0)\bigr)=I(b)$.
2. The following are equivalent: $I(b)=0$; $\xi^-(0)=\xi^+(0)$; the equation $\xi'=A(s)\xi+b(s)$ has a solution that is bounded on $\mathbb R$.
3. If these conditions hold, then $\xi^-$ and $\xi^+$ together form a bounded solution $\xi^*$ on $\mathbb R$, and the solutions that are bounded on $\mathbb R$ are $\xi^*(s)+c\,f(\gamma(s))$ with $c\in\mathbb R$.

## Depends on

- [Bounded solutions on a half-line of the linear equation along a saddle loop](bounded-solutions-on-a-half-line-along-a-saddle-loop.md)
- [Planar determinant](../../../../Geometry/euclidean-geometry/area-and-volume/lune-of-hippocrates/det2.md)
- [Divergence](../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)

## Proof depends on

- [The bounded adjoint line along a planar saddle loop](weighted-normal-along-a-saddle-loop.md)
- [Fundamental theorem of calculus on a finite interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Integral of exponential decay](../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/integral-exp-decay.md)

## Expansion

Show that for every bounded continuous $b$ bounded solutions $\xi^\pm$ with the normal condition exist, so that item 2 becomes a criterion without this assumption.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §13.3, pp. 335–337 (not read; unverified): background, for the integral with the weight.
- The statement in this form and its proof are derived here.
