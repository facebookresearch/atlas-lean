# Divergence test for stability of a planar periodic orbit

Let $f$ be a $C^1$ vector field on an open subset of $\mathbb R^2$, and let $\gamma$ be a nonconstant periodic solution of least positive period $T$. Set

$$
I=\int_0^T\bigl(\partial_1 f_1+\partial_2 f_2\bigr)(\gamma(t))\,dt.
$$

If $I<0$, the orbit traced by $\gamma$ is asymptotically stable. If $I>0$, it is unstable, meaning that it is not stable as an orbit.

## Depends on

- [Divergence of a vector field](../../../../../Probability/stochastic-calculus/fokker-planck-equation/divergence.md)
- [Is Periodic Orbit](../../lyapunov-s-direct-method/is-periodic-orbit.md)
- [Stability of a periodic orbit as a set](stability-of-a-periodic-orbit-as-a-set.md)
- [Asymptotic stability of a periodic orbit](asymptotic-stability-of-a-periodic-orbit.md)
- [Jacobian matrix](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Neutral direction of the time-period map](neutral-direction-of-the-time-period-map.md)
- [One-period determinant from divergence along the orbit](one-period-determinant-from-divergence.md)
- [Fixed-time and section-return linearizations](../../../../../Dynamics/smooth-dynamics/transverse-multipliers-of-a-periodic-orbit/fixed-time-and-section-return-linearizations.md): the local return map with return time near $T$.
- [Local invertibility of the section return map](../../../../../Dynamics/smooth-dynamics/transverse-multipliers-of-a-periodic-orbit/local-invertibility-of-the-section-return-map.md): the determinants of the two linearizations agree.

## Expansion

Write $\Phi(t,y)=\Phi_t(y)$ for the solution of $\dot x=f(x)$ at time $t$ that starts at $y$. In all four steps $\Sigma$ is a small transversal arc through $\gamma(0)$ that meets the orbit of $\gamma$ only there, and the return is the one after about one period: for $y\in\Sigma$ near $\gamma(0)$ let $\tau(y)$ be the $C^1$ solution of $\Phi(\tau(y),y)\in\Sigma$ with $\tau(\gamma(0))=T$, and put $P_\Sigma(y)=\Phi(\tau(y),y)$. A longer section can meet the orbit earlier, at another point.

- Prove that the orbit of $\gamma$ is (asymptotically) stable if and only if $\gamma(0)$ is an (asymptotically) stable fixed point of the local Poincaré map $P_\Sigma$ (Teschl, 2012, §12.2, Lemma 12.2, p. 317).
- Prove that for a planar vector field the derivative of $P_\Sigma$ at $\gamma(0)$ is the number $\det D\Phi_T(\gamma(0))$, since the flow direction contributes the eigenvalue $1$ of $D\Phi_T(\gamma(0))$ (Teschl, 2012, §12.2, Theorem 12.4 and Corollary 12.5, (12.10), pp. 317–318).
- Prove that if all eigenvalues of $dP_\Sigma(\gamma(0))$ lie inside the unit circle, then the orbit of $\gamma$ is asymptotically stable (Teschl, 2012, §12.2, Corollary 12.3, p. 317).
- Prove that if all eigenvalues of $dP_\Sigma(\gamma(0))$ lie outside the unit circle, then the orbit of $\gamma$ is not stable (used without proof in Teschl, 2012, §12.2, before Lemma 12.6, pp. 318–319).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), AMS Graduate Studies in Mathematics 140, §12.2, pp. 318–319, Corollary 12.5, (12.10)–(12.11), and Lemma 12.6, (12.12); the stability convention is §12.1, p. 315, (12.1).
