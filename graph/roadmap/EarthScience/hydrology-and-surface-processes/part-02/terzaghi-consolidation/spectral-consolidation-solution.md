# Spectral solution and initial trace for consolidation

Let $H_{\mathrm{dr}}>0$ be the drainage path, $c_v>0$ the consolidation coefficient and $z$ depth
from a drained face. For $n=1,2,\ldots$ choose the layer thickness $L$ and frequencies $q_n$
for one of the following geometries:

- Two drained faces: $L=2H_{\mathrm{dr}}$ and $q_n=n\pi/L$.
- One drained face and an impermeable opposite face: $L=H_{\mathrm{dr}}$ and $q_n=(n-\tfrac12)\pi/L$.

In $X=L^2((0,L),dz;\mathbb R)$ put

$$
e_n(z)=\sqrt{2/L}\sin(q_nz),\qquad a_n(f)=\int_0^L f(z)e_n(z)\,dz,\qquad d_n=c_vq_n^2.
$$

These modes form an orthonormal basis of $X$. Their displayed representatives satisfy
$e_n(0)=0$ and, respectively, $e_n(L)=0$ for double drainage or $e_n'(L)=0$ for single drainage.
Define the operator $A$ by

$$
D(A)=\left\{g\in X:\sum_{n=1}^\infty d_n^2|a_n(g)|^2<\infty\right\},
\qquad Ag=-\sum_{n=1}^\infty d_na_n(g)e_n.
$$

For every initial excess pore pressure $f\in X$ and every $T>0$, the problem
$u(0)=f$, $u'(t)=Au(t)$ for $0<t\le T$ has exactly one solution in

$$
C([0,T];X)\cap C^1((0,T];X)\cap C((0,T];D(A)).
$$

The derivative at $T$ is from the left and the norm on $D(A)$ is $\|g\|_2+\|Ag\|_2$.
The solution is

$$
u(t)=S(t)f=\sum_{n=1}^\infty e^{-d_nt}a_n(f)e_n,\qquad 0\le t\le T.
$$

All vector series converge in $X$. For $t\ge 0$ one has $\|S(t)f\|_2\le\|f\|_2$, and
$\lim_{t\downarrow0}\|S(t)f-f\|_2=0$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the pressure coefficients.
- [The sine Hilbert basis of $L^2([0,1])$](../../../../Analysis/ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): the two-drainage basis in unit coordinates.
- [Sine expansion for a layer with one drained face](consolidation-sine-series.md): the mixed basis in unit coordinates.
- [Continuous map](../../../../Topology/topological-spaces/continuous-map.md): continuity in the two norms.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): time regularity.

## Proof depends on

- [Change of variables on the line](../../../../Analysis/real-functions/integration/change-of-variables-on-an-interval.md): normalization on the physical interval.
- [Series formula for a diagonal operator](../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/diagonal-operator-eq-tsum.md): the bounded solution maps.
- [Coordinates of a diagonal operator](../../../../Analysis/operator-theory/integral-and-multiplication/diagonal-operators/repr-diagonal-operator-apply.md): the coefficients at time $t$.
- [Squared $\ell^2$ norm](../../../../Analysis/function-spaces/rellich-kondrachov-theorem/norm-sq-eq-tsum.md): the contraction bound.
- [Dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): limits of squared coefficient errors.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): time difference quotients and uniqueness of the scalar modes.

## Expansion

Separate the initial trace in $X$, positive-time differentiation in $X$ and continuity in the graph norm.

## Sources

- Arnold Verruijt, [*Soil Mechanics*](https://geo.verruijt.net/software/SoilMechBook2012.pdf#page=102), Delft University of Technology, 2012 screen version, §16.1, (16.1)–(16.4) and Figure 16.1, p. 102, for the equation and drainage geometries. Verruijt measures height from the impermeable face and takes constant initial pressure.
- Luca Lorenzi, Alessandra Lunardi, Giorgio Metafune and Diego Pallara, [*Analytic Semigroups and Reaction-Diffusion Problems*](https://people.dmi.unipr.it/alessandra.lunardi/LectureNotes/I-Sem2005.pdf#page=51), Internet Seminar 2004–2005, 16 February 2005, §4.1, Definition 4.1.1(ii), p. 51, for the solution class. The result for the two real sine expansions is derived here.
