# Weighted coefficient of an eigenfunction

Let $a<b$ be real and let $p,p',q,r$ be continuous on $[a,b]$, with $p,r>0$ and $q\ge0$ throughout. Consider real eigenfunctions of

$$
(py')'-qy+\lambda r y=0\quad(a<x<b),\qquad
\alpha_1y(a)-\alpha_2y'(a)=0,\quad \beta_1y(b)+\beta_2y'(b)=0.
$$

The four boundary constants are nonnegative, and neither pair is $(0,0)$. An eigenfunction $y$ is a nonzero real $C^2$ solution for some real $\lambda$. Endpoint derivatives are taken from within the interval.

For a real function $f$ on $[a,b]$ with $fyr$ integrable, its coefficient along $y$ with weight $r$ is

$$
C_r(f,y)=\frac{\int_a^b f(s)y(s)r(s)\,ds}{\int_a^b y(s)^2r(s)\,ds}.
$$

## Depends on

- [Regular Sturm–Liouville equation](../regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Regular Sturm–Liouville operator with separated boundary conditions](../regular-sturm-liouville-spectral-theory/separated-boundary-operator.md): the real eigenfunctions and weighted inner product, with boundary conditions written here in terms of the ordinary derivative.
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

None.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf#page=279), sixth edition, version 6.12, §5.1.1, (5.2) and the regularity convention after Theorem 5.1.1, pp. 274–275; §5.1.2, pp. 276–277, for the weight; §5.1.4, (5.4), p. 279, for the coefficient.
