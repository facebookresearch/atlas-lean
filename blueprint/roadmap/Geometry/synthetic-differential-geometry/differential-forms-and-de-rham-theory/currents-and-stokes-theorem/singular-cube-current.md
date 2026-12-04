# The current of a singular cube

Let $\mathcal E$ be a topos and $R$ a commutative ring object satisfying the Kock–Lawvere axiom, with
a preorder $\leq$ compatible with its ring structure satisfying the integration axiom, with
$\mathcal E$ stably cartesian closed.
Let $M$ be an object and $f:I^n\to M$ a map, where $I^n=|[0,1]|^n$ carries the rectangle current
$[0,1]\times\dots\times[0,1]$. The **current of $f$** is the push-forward $f_*(I^n)$, so that

$$
\int_f\theta:=\int_{f_*(I^n)}\theta=\int_{[0,1]\times\dots\times[0,1]}f^*\theta
=\int_0^1\cdots\int_0^1\theta\bigl((d_1,\dots,d_n)\mapsto f(t_1+d_1,\dots,t_n+d_n)\bigr)\,dt_1\cdots dt_n
$$

for an $R$-valued $n$-form $\theta$ on microcubes of $M$; the last expression is the integral of
$\theta$ along the finite cube $f$ in the sense of Moerdijk and Reyes. The **boundary** $\partial f$ of
$f$ is the push-forward along $f$ of the geometric boundary of $[0,1]\times\dots\times[0,1]$.

## Depends on

- [Rectangle currents and their geometric boundary](rectangle-currents.md)
- [Currents](currents.md)

## Proof depends on

## Sources

- A. Kock, *Synthetic Differential Geometry*, 2nd ed., LMS Lecture Note Series 333,
  Cambridge University Press, 2006, §I.15, the currents $f_*(I^n)$ and $\partial f$ in Corollary 15.2 and its proof, with (15.1). [Author's copy](https://tildeweb.au.dk/au76680/sdg99.pdf).
- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*, Springer, 1991,
  [doi:10.1007/978-1-4757-4143-8](https://doi.org/10.1007/978-1-4757-4143-8), §IV.1, the integral of a form along a finite $n$-cube.
