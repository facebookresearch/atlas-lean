# Interval length counts from Dirichlet heat content

Let an open subset of the line have finite total length $L>0$. Its component intervals have lengths $\ell_j>0$, repeated with multiplicity, with $\sum_j\ell_j=L$. Start each interval at temperature one and hold **both** endpoints at zero for positive times, with the same known diffusivity $\kappa>0$. The initial condition is in $L^2$; no compatibility with the endpoint values at time zero is required. Measure the total remaining heat $H(t)=\int u(t,x)\,dx$ for $t>0$. This is heat content, not the heat trace, nor free diffusion that can cross a gap and return.

The exact function $H$ determines every length with its multiplicity, but neither the gaps nor the order of the components. Set $b=\pi^2\kappa$ and let $\mathfrak m$ be the arithmetic Möbius function. Then

$$S(t):=\sum_j\ell_j e^{-bt/\ell_j^2}=\frac{\pi^2}{8}\sum_{k\ge1,\ k\ {\rm odd}}\frac{\mathfrak m(k)}{k^2}H(k^2t).$$

The right-hand side separates fundamental decay rates even when an odd harmonic of one interval coincides with a fundamental or harmonic of another.

For $0<D<1$ put $\alpha=(1-D)/2$, $N(x)=\#\{j:\ell_j>x\}$, and $Z_o(v)=\sum_{k\ge1,\ k\ {\rm odd}} k^{-v}$ for $v>1$. For every $A>0$ the following asymptotics are equivalent:

$$N(x)\sim A x^{-D}\quad(x\downarrow0),\qquad L-H(t)\sim A\,\frac{8}{\pi^2} Z_o(1+D)\,\Gamma(1-\alpha)b^\alpha\frac{D}{1-D}\,t^\alpha\quad(t\downarrow0).$$

Equivalently the inner boundary layer of thickness $\epsilon$, the set of points of the open set at distance less than $\epsilon$ from its complement, has length asymptotic to $2^{1-D}A\epsilon^{1-D}/(1-D)$ as $\epsilon\downarrow0$. The equivalence concerns a finite **positive leading coefficient**, not merely the logarithmic decay exponent. It requires no regular spacing of the lengths or unproved converse from a Laplace asymptotic.

## Depends on

- [Sine basis functions on $[0, 1]$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): on a component of length $\ell$, in the local coordinate $0<x<\ell$, the Dirichlet modes are the scaled sine functions $\sqrt{2/\ell}\sin(k\pi x/\ell)$, $k\ge1$.
- [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md): $\mathfrak m$ in the inversion formula.
- [Euler gamma function](../../../special-functions/gamma-function/euler-gamma-function/measurable-gamma.md): $\Gamma(1-\alpha)$ in the asymptotic constant.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md)
- [Möbius inversion formula for divisor sums](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)

## Expansion

A good expansion links:

- a page for the decomposition of an open subset of the line into countably many disjoint open intervals, its components;
- a page for the Dirichlet heat problem on one interval with initial value one and its odd sine series, giving the heat content of a component, with modes from the [sine basis](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md) and its [second derivative](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md) (Ivrii, §6.1.1, (6.1.1)–(6.1.9), for the problem and its sine-series solution);
- a page for the heat content of the open set as the sum over components, using [dominated convergence](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) and [Fubini's theorem](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md);
- a page for the odd-index inversion formula for $S(t)$, from the divisor-sum identity of the [Möbius function](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md) as in [Möbius inversion](../../../../NumberTheory/arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md);
- a page showing that $S$ determines every length with its multiplicity;
- a page relating the small-time asymptotics of $L-H(t)$ and $L-S(t)$ through the odd harmonics and $Z_o(1+D)$;
- a page writing $L-S(t)$ as a Laplace transform of the tail function of the measure $\sum_j\ell_j\delta_{b/\ell_j^2}$, with the Tauberian lemma for its nonincreasing tail (power asymptotics with the [gamma function](../../../special-functions/gamma-function/euler-gamma-function/measurable-gamma.md) constant);
- a page passing from that tail function to the counting function $N(x)$;
- a page for the length of the inner boundary layer in terms of the component lengths.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1)–(6.1.9), printed pp. 209–210, for the heat problem on one interval with Dirichlet endpoint conditions and the sine-series form of its solution, the setting the page uses on each component. The main result is derived here.
