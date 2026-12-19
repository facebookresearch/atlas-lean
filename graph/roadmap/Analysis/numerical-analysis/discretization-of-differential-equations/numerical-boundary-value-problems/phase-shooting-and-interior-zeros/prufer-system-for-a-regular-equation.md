# Differential equations for the Prüfer phase and radius

Let $a<b$ be real, $I=(a,b)$, and $\lambda\in\mathbb R$. Take real functions $p\in C^1[a,b]$ and $q,r\in C[a,b]$, with $p$ and $r$ strictly positive on $[a,b]$. Let $u\in C^2(I,\mathbb R)$ be nontrivial. Take real $C^1$ functions $\rho,\theta$ on $I$ with $\rho>0$ and

$$
u=\rho\sin\theta,\qquad pu'=\rho\cos\theta.
$$

Here $\theta$ is a continuous choice of angle, not reduced modulo $2\pi$ at each point. Primes denote derivatives with respect to $x\in I$.

Then $-(pu')'+qu=\lambda ru$ on $I$ if and only if both equations

$$
\begin{aligned}
\theta'&=\frac{\cos^2\theta}{p}+(\lambda r-q)\sin^2\theta,\\
\rho'&=\frac{\rho}{2}\left(\frac{1}{p}+q-\lambda r\right)\sin(2\theta)
\end{aligned}
$$

hold on $I$.

## Depends on

- [Prüfer coordinates of a nonzero solution](prufer-radius-and-continuous-phase.md)
- [Regular Sturm–Liouville equation](../../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/regular-sturm-liouville-spectral-theory/regular-equation.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Real sine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-sine.md)
- [Real cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/real-cosine.md)

## Proof depends on

- [Derivative of a product of functions with values in a normed algebra](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Derivative of the sine of a real function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/derivative-of-a-sine-composite.md)
- [Derivative of the cosine of a real function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/derivative-of-a-cosine-composite.md)
- [Sum of squares of real sine and cosine](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/sine-cosine-squares.md)
- [Sine of twice a real angle](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/real-sine-and-cosine/sine-of-twice-a-real-angle.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=178), Graduate Studies in Mathematics 140, AMS (2012), author’s preliminary version, §5.5, pp. 166–167, (5.81)–(5.85) and the choice of angle before (5.85); Problem 5.24, p. 174; §5.3, p. 153, (5.43)–(5.45).
