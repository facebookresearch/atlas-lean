# Exterior energy of a radial wave beyond a moving sphere

For the unit-speed wave equation on $\mathbb R^3$, take real functions $f,g$ on $[0,\infty)$ such that $x\mapsto f(|x|)$ and $x\mapsto g(|x|)$ are smooth on $\mathbb R^3$ and supported in $|x|\le R$ for some $R>0$. Let $u\in C^2(\mathbb R\times\mathbb R^3)$ be the classical solution of $u_{tt}=\Delta u$ with $u(0,x)=f(|x|)$ and $u_t(0,x)=g(|x|)$, and write $\nabla u$ for its gradient in $x$. For $s\in\mathbb R$ set

$$
 F(s)=\tfrac12 s f(|s|)+\tfrac12\int_s^\infty y g(|y|)\,dy.
$$

Fix any $a\in\mathbb R$. For $t>\max(R,-a)$, the energy outside the sphere $|x|=t+a$ is exactly

$$
 \frac12\int_{|x|>t+a}\big(|u_t(t,x)|^2+|\nabla u(t,x)|^2\big)\,dx
 =4\pi\int_a^\infty |F'(s)|^2\,ds+\frac{2\pi |F(a)|^2}{t+a}.
$$

Thus its limit as $t\to\infty$ is the first term on the right. If $F(a)\ne0$, the exterior energy strictly decreases to that limit; if $F(a)=0$, it already equals the limit at every such time.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md)
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md)

## Proof depends on

- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md)
- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md)
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md)
- [Change of variables to spherical coordinates](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md)

## Expansion

A good expansion links:

- a page stating that the classical solution with radial data is radial, $u(t,x)=U(t,|x|)$ with $U$ even in its second variable;
- a page stating that $W(t,s)=s\,U(t,s)$ solves the wave equation on the line with data $s f(|s|)$ and $s g(|s|)$;
- a page stating that $W(t,s)=F(s-t)$ wherever $t>0$ and $s+t>R$;
- a page stating that for $|x|=r\ge t+a$ the energy density equals $r^{-2}\big(F'(r-t)^2-\tfrac12\tfrac{d}{dr}[F(r-t)^2/r]\big)$;
- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md);
- [Euclidean three-space](../../../../potential-theory/harmonic-extension-to-a-half-space/r3.md);
- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md);
- [Finite speed of propagation and domain of dependence for the wave equation](../finite-speed-of-propagation-for-wave-equation.md);
- [D'Alembert's formula for the wave equation on the line](../../../wave-equation-on-the-line/d-alembert-s-formula.md);
- [Change of variables to spherical coordinates](../../../../real-functions/multivariable-calculus/integration-in-several-variables/integral-comp-spherical-symm.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), equation (9.2.2), printed p. 289, for the local energy density of the wave equation.

- T. Duyckaerts, C. Kenig and F. Merle, *Universality of blow-up profile for small radial type II blow-up solutions of the energy-critical wave equation*, J. Eur. Math. Soc. 13 (2011), 533–599, proof of Lemma 4.2, (4.4), p. 554, and proof of Corollary 4.3, (4.8), p. 556. Their one-dimensional radial profiles give the exterior energy, with a trace contribution from integration by parts. C. Kenig, A. Lawrie, B. Liu and W. Schlag, *Channels of energy for the linear radial wave equation*, Adv. Math. 285 (2015), 877–936, §1, (4)–(6), p. 2 of arXiv:1409.3643v1, give the boundary term and its decay along the exterior cone. The explicit correction for the compact smooth outgoing profile and its strict-decrease or constancy alternative are derived here.
