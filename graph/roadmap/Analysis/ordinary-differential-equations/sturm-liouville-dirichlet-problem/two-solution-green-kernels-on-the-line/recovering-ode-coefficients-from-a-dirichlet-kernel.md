# Recovering two ODE coefficients from one Dirichlet Green kernel

Let $Lu=u''+p(x)u'+q(x)u$ have continuous real coefficients on $[a,b]$. Suppose the only solution of $Lu=0$ vanishing at both ends is zero. Use the Green kernel $G$ with the convention $u(x)=\int_a^b G(x,y)f(y)\,dy$ solves $Lu=f$ with those zero endpoint values. Then

$$
G(x,y)=\exp\!\left(-\int_y^x p(t)\,dt\right)G(y,x).
$$

At every interior $x$ there exists an interior $y\ne x$ with $G(x,y)\ne0$. Keeping such a $y$ fixed, one recovers **both** coefficients at $x$ from the same kernel:

$$
p(x)=-\frac{d}{dx}\log\!\left(\frac{G(x,y)}{G(y,x)}\right),\qquad
q(x)=-\frac{\partial_1^2G(x,y)+p(x)\partial_1G(x,y)}{G(x,y)}.
$$

The ratio is positive even when the kernel values are negative. There is no hypothesis that $G(x,x)$ be nonzero. In particular the unweighted kernel is symmetric everywhere if and only if $p$ vanishes identically.

## Depends on

- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): for two solutions $u,v$ use $W=uv^\prime-u^\prime v$. The integration variable of $G$ is measured with ordinary Lebesgue measure, not an integrating-factor weight.

## Proof depends on

- [Global existence and uniqueness for homogeneous linear ODEs](../../linear-systems-and-fundamental-matrices/exists-unique-has-deriv-at-eq-continuous.md): choose $u(a)=0,u^\prime(a)=1$ and $v(b)=0,v^\prime(b)=1$ by applying first-order initial-value uniqueness to $(u,u^\prime)$ (extend the coefficients continuously outside the closed interval). The two solutions are independent: dependence would give a nonzero solution satisfying both Dirichlet conditions. Thus $W(y)\ne0$ everywhere, since a zero Wronskian at one point gives proportional initial states and hence dependent solutions.
- [Derivative jump of the Green kernel at the diagonal](deriv-within-kernel-jump.md): the two homogeneous branches can be written without division by either solution: $G(x,y)=u(\min(x,y))v(\max(x,y))/W(y)$. They obey the endpoint conditions and agree on the diagonal. The right derivative minus the left derivative in $x$ at $y$ is $(uv^\prime-u^\prime v)(y)/W(y)=1$, also at a node. Splitting the forcing integral at $x$ and differentiating twice now gives $Lu=f$; nonresonance gives uniqueness. This verifies the sign for the monic expression with positive second derivative.
- [Abel’s identity for solutions of a scalar linear equation](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/abel-identity-for-scalar-solutions.md): the numerator of the product formula is symmetric. Abel’s identity yields $W(x)/W(y)=\exp(-\int_y^x p)$, proving the claimed identity even where both kernel values vanish. To recover the ratio at a particular $x$, if $u(x)\ne0$ take $y>x$ near $b$ with $v(y)\ne0$, possible because $v^\prime(b)=1$. If $u(x)=0$, then $v(x)\ne0$ by the Wronskian; take $y<x$ near $a$ with $u(y)\ne0$. The two values remain nonzero for $x$ in a sufficiently small neighborhood with $y$ fixed. Differentiation of the ratio identity yields $p$ there, and the off-diagonal homogeneous equation yields $q$. Symmetry makes the logarithm zero locally at each interior point, hence $p=0$ on the closed interval by continuity; the converse follows at once from the identity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=251), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239; (6.A.12)–(6.A.17), pp. 240–241. The endpoint-normalized product kernel is given there. The transpose ratio, its use to identify the two coefficients, and the nonvanishing choice of a second point are deductions.
