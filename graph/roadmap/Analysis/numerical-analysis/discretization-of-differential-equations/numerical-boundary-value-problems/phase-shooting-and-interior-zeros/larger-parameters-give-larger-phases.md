# A larger parameter gives a larger Prüfer phase

Let $a<b$, let $p\in C^1[a,b]$ and $q,r\in C[a,b]$ be real with $p,r>0$, and let $\lambda_0<\lambda_1$ be real numbers. For $i=0,1$ let $u_i$ be a nonzero real solution on $[a,b]$ of $-(pu')'+qu=\lambda_iru$, and let $\theta_i$ be a continuous Prüfer angle of $u_i$, in the convention $u=\rho\sin\theta$, $pu'=\rho\cos\theta$ with $\rho>0$. If $c\in[a,b)$ and $\theta_0(c)\le\theta_1(c)$, then

$$
\theta_0(x)<\theta_1(x)\qquad\text{for every }x\in(c,b].
$$

Equal angles at $c$ are allowed, and the two solutions need not agree there.

## Depends on

- [Prüfer coordinates of a nonzero solution](prufer-radius-and-continuous-phase.md)

## Proof depends on

- [Differential equations for the Prüfer phase and radius](phase-and-radius-differential-equations.md)
- [Local Lipschitz control in the scalar state, uniform in time](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/uniform-local-lipschitz-condition-in-the-state.md): the phase equation has this property, since the derivative of its right-hand side in the angle is bounded on $[a,b]\times\mathbb R$.
- [Ordered differential residuals preserve order and any strict separation](../../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/differential-inequalities-and-comparison/order-comparison-for-scalar-equations/comparison-under-ordered-differential-residuals.md)
- [The Prüfer phase crosses half-turns upwards](upward-half-turn-crossings.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=179), AMS Graduate Studies in Mathematics 140, §5.5, p. 168, the comparison of two parameters that follows (5.88) and rests on Theorem 1.3, p. 27; (5.85) and (5.87), p. 167.
