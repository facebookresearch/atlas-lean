# Atoms at roots of unity give a late degenerate critical point of circle heat flow

Let $m\ge1$ be an integer and $0<\delta\le1$. Let $\nu_m$ put mass $1/m$ at each angle $2\pi k/m$ for the integers $0\le k<m$, let $\nu'$ put mass $1/(m+1)$ at each angle $(2k+1)\pi/(m+1)$ for the integers $0\le k\le m$, and let $\mu_\delta=\delta\nu_m+(1-\delta)\nu'$, a Borel probability measure on $\mathbb R/2\pi\mathbb Z$. With $a_j=\int e^{-ijx}\,d\mu_\delta(x)$, every $a_j$ is real, $a_j=0$ for $1\le j<m$ and $a_m=\delta$. Let $u$ be the heat evolution of $\mu_\delta$ and

$$
t_0=\frac{\log(1/\delta)+2\log((m+1)/m)}{2m+1} .
$$

Then for every sufficiently small $\delta$, depending only on $m$, there is a time $t^*\ge t_0-\delta$ at which $x=0$ is a degenerate critical point of $u(t^*,\cdot)$: $u_x(t^*,0)=u_{xx}(t^*,0)=0$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [Heat evolution of a Borel probability measure on the circle](heat-evolution-of-a-probability-measure-on-the-circle.md)

## Proof depends on

- [Heat evolution of a Borel probability measure on the circle](heat-evolution-of-a-probability-measure-on-the-circle.md): the series for $u$ and its termwise derivatives in $x$.
- [Sum std Add Char dot](../../../discrete-fourier-analysis/character-sums-of-linear-and-affine-forms-over-z/sum-std-add-char-dot.md): in one coordinate: $\sum_{k=0}^{N-1}e^{-2\pi ijk/N}$ is $N$ if $N\mid j$ and $0$ otherwise; the shifted roots add the factor $e^{-ij\pi/(m+1)}$.
- [Exponentiating a residue class](../../../discrete-fourier-analysis/the-standard-circle-character-of-a-cyclic-group/exponentiating-a-residue-class.md): the standard character $k\mapsto e^{2\pi ik/N}$ of $\mathbb Z/N\mathbb Z$.
- [Linear lower bound for the exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): $e^x\ge1+x$, for the estimate at $t_0-\delta$.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): continuity in $t>0$ of the scaled quantity $\Phi(t)=-u_{xx}(t,0)e^{m^2t}/(2\delta)$, and its limit $m^2$ as $t\to\infty$.
- [Intermediate value theorem](../../../../real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): a zero of $u_{xx}(\cdot,0)$ after $t_0-\delta$.

## Expansion

- Formalize the statement, derived here.

## Sources

- Derived here.
