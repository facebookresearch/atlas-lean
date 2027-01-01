# Convex flux laws from entropy loss at two shock strengths

In the scalar law $u_t+F(u)_x=0$ on the line take a flux

$$F(v)=\gamma v^2/2+\alpha v+\beta+f(v),\qquad \gamma>0\text{ known},\quad f\in\mathcal S(\mathbb R)\text{ real},\quad \gamma+f''>0.$$

Here $\mathcal S$ is the Schwartz class. For every labeled state midpoint $m\in\mathbb R$ produce the decreasing shock from $m+r$ to $m-r$, where the half-strength $r>0$ is fixed. For the quadratic entropy $\eta(v)=v^2/2$ and its flux $q'(v)=vF'(v)$, observe $D_r(m)$, the **negative** coefficient of $\delta(x-st)$ in $\partial_t\eta(u)+\partial_xq(u)$. The Dirac mass here is integrated against $dt$ along the front, not geometric arclength. No speed $s$, spatial profile, or flux value is observed. Define the background-subtracted, normalized data $H_r=(D_r-2\gamma r^3/3)/(2r)$.

Two strength profiles $H_r,H_{2r}$ determine the perturbation $f$. Use the unitary Fourier transform with angular frequency $\xi$, $\widehat h(\xi)=(2\pi)^{-1/2}\int_{\mathbb R}h(m)e^{-im\xi}\,dm$, and put $A(z)=\cos z-\sin z/z$ for $z\ne0$, $A(0)=0$, $A_1=A(r\xi)$, $A_2=A(2r\xi)$ and $S=A_1^2+A_2^2$. Then $S>0$ for $\xi\ne0$, and there $\widehat f=(A_1\widehat{H_r}+A_2\widehat{H_{2r}})/S$. Call a real $f\in\mathcal S(\mathbb R)$ with $\gamma+f''>0$ admissible. Range test: real Schwartz functions $Y_1,Y_2$ are the profiles $H_r,H_{2r}$ of an admissible $f$ if and only if $A_2\widehat Y_1=A_1\widehat Y_2$ for $\xi\ne0$ and $(A_1\widehat Y_1+A_2\widehat Y_2)/S$ extends to a Schwartz function whose inverse transform $f$ satisfies $\gamma+f''>0$. The affine part of $F$ is entirely invisible. The stable norm of $f$ has Fourier weight $w(r\xi)=\min(1,|r\xi|^2)$: there are absolute constants $0<c<C$ such that

$$ c\|w(r\xi)\widehat f(\xi)\|_2\le (\|H_r\|_2^2+\|H_{2r}\|_2^2)^{1/2}\le C\|w(r\xi)\widehat f(\xi)\|_2.$$

The same bounds hold for differences, and the quadratic order of vanishing at low frequency is sharp: with $\min(1,|r\xi|^a)$ in place of $w$, the lower bound fails for every $a<2$ and the upper bound fails for every $a>2$. For half-strengths $\rho>0$ write $H_\rho=(D_\rho-2\gamma\rho^3/3)/(2\rho)$. A finite set of half-strengths has a uniform **high-frequency** lower bound if there are $c,Z>0$ such that the sum of $\|H_\rho\|_2^2$ over the set is at least $c\|f\|_2^2$ for every admissible $f$ with $\widehat f=0$ on $|r\xi|\le Z$. One strength already gives exact uniqueness in this class but has no uniform high-frequency lower bound. For general half-strengths $r,\lambda r$ with fixed $\lambda>0$, a uniform **high-frequency** lower bound holds exactly when $\lambda$ is rational with reduced numerator and denominator of opposite parity. This last assertion concerns sufficiently large $|r\xi|$, not potential finite-frequency zeros of an arbitrary pair.

## Depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)
- [Schwartz functions and their seminorm topology](../../../distributions/tempered-distributions/definitions-and-examples/schwartz-space.md)
- [Plancherel inner-product identity on $L^2$](../../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md)

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md)

## Expansion

A good expansion links:

- the trapezoid form $D_\rho(m)=\rho[F(m+\rho)+F(m-\rho)]-\int_{m-\rho}^{m+\rho}F$ of the quadratic entropy defect of a straight shock, from the jump speed and the entropy jump coefficient (Ivrii, §12.1, (12.1.8) and (12.1.10)–(12.1.13));
- the Fourier multipliers of a symmetric translate average and of a box average on the line;
- the absence of common nonzero zeros of $A(z)$ and $A(2z)$, and the two-sided bound $A(z)^2+A(2z)^2\asymp\min(1,z^2)^2$;
- the equivalence between a uniform high-frequency lower bound for a Fourier multiplier on $L^2(\mathbb R)$ and a positive lower limit of its symbol at infinity;
- the pigeonhole bound $\|h\lambda\|<1/N$ for some $1\le h\le N$ (Dirichlet's approximation theorem) and the resulting density of $k\lambda$ modulo one along any tail, for irrational $\lambda$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6)–(12.1.8), printed pp. 351–352, for the conservation law and straight-jump speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the quadratic entropy, jump defect and inequality. The sign of the jump coefficient is posed as an exercise in Exercise 12.1.1, printed p. 353.
- The main result is derived here.
