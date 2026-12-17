# Eigenfunctions with Neumann or periodic endpoint conditions

Fix $a<b$ and a real parameter $\lambda$. Consider real functions $y$ of class $C^2$ on $[a,b]$ satisfying $y''+\lambda y=0$ in the interior. In the **Neumann** problem the endpoint conditions are

$$y'(a)=y'(b)=0.$$

In the **periodic** problem both the values and the derivatives must match:

$$y(a)=y(b),\qquad y'(a)=y'(b).$$

Derivatives at the ends are taken from inside the interval. For either choice, $\lambda$ is an eigenvalue if the problem has a solution that is not identically zero. Such a solution is an eigenfunction; the eigenspace consists of all solutions at that parameter, including zero.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): here the order is two on a closed interval.
- [Right derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-right-deriv.md): its definition for a real function gives the inward derivative at $a$.
- [Left derivative of the pressure](../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/pressure-left-deriv.md): its definition for a real function gives the inward derivative at $b$.

## Sources

- Mathlib, [derivative within a set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L123 "HasDerivWithinAt").

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §4.1.2, equations (4.2)–(4.3) and the definition of eigenvalues and eigenfunctions just below them, p. 190.
