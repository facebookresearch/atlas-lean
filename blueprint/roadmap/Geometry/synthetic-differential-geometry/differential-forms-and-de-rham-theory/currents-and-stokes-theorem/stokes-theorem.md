# Stokes' theorem for rectangles and singular cubes

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom, with
a preorder $\leq$ compatible with its ring structure satisfying the integration axiom, with
$\mathcal E$ stably cartesian closed. For $a_1\leq b_1,\dots,a_n\leq b_n$, an $R$-valued $n$-form
$\omega$ on microcubes in $U=|[a_1,b_1]|\times\dots\times|[a_n,b_n]|\subseteq R^n$ determines
$f:U\to R$ by $\omega\bigl((d_1,\dots,d_n)\mapsto(x_1+d_1,\dots,x_n+d_n)\bigr)=f(x_1,\dots,x_n)$, and
the **rectangle current** $[a_1,b_1]\times\dots\times[a_n,b_n]$ on $U$ is

$$
\int_{[a_1,b_1]\times\dots\times[a_n,b_n]}\omega:=\int_{a_n}^{b_n}\cdots\int_{a_1}^{b_1}f(x_1,\dots,x_n)\,dx_1\cdots dx_n .
$$

Its *geometric boundary* is the alternating sum, with the signs of the boundary of infinitesimal
rectangles, of its $2n$ faces: the push-forwards of the $(n-1)$-dimensional rectangle currents
obtained by omitting $[a_i,b_i]$, along the maps inserting $a_i$ or $b_i$ as $i$th coordinate. Then:

1. (Stokes) the geometric boundary of a rectangle current agrees with its boundary as a current:
   $\int_{\partial_{\mathrm{geom}}\Gamma}\theta=\int_\Gamma d\theta$ for every $(n-1)$-form $\theta$;
2. for every $(n-1)$-form $\theta$ on an object $M$ and every map $f:I^n\to M$, where
   $I^n=|[0,1]|^n$ carries the rectangle current $[0,1]\times\dots\times[0,1]$,
   $\int_fd\theta=\int_{\partial f}\theta$, where $\int_f:=\int_{f_*(I^n)}$ and $\partial f$ is the
   push-forward of the geometric boundary.

## Depends on

- [The coboundary of forms on microcubes](../classical-differential-forms/exterior-derivative.md)
- [Currents and infinitesimal rectangles](infinitesimal-current.md)
- [Closed intervals of the line](../../synthetic-calculus-and-integration/the-integration-axiom/closed-interval.md)
- [The integration axiom](../../synthetic-calculus-and-integration/the-integration-axiom/integration-axiom.md)
- [Primitives on closed intervals](../../synthetic-calculus-and-integration/the-integration-axiom/primitives-on-closed-intervals.md)
- [Rules for integrals](../../synthetic-calculus-and-integration/the-integration-axiom/rules-for-integrals.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.15, (15.1)–(15.3), the faces of the current (15.2), Theorem 15.1 (Stokes; the
  proof is given for $n=2$) and Corollary 15.2. [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
