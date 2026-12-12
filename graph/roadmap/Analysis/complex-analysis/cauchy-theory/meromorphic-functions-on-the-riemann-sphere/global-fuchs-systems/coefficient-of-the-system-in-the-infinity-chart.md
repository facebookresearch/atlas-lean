# Simple-pole test in the reciprocal coordinate for a linear system

Suppose the entries of $A(z)$ are holomorphic for sufficiently large $|z|$. Under $\zeta=1/z$, a solution $w$ of $w^{\prime}=Aw$ becomes $v(\zeta)=w(1/\zeta)$, whose equation on the punctured chart is

$$v^{\prime}(\zeta)=\widetilde A(\zeta)v(\zeta),\qquad \widetilde A(\zeta)=-\zeta^{-2} A(1/\zeta).$$

Consequently the system has at most a simple pole at infinity precisely when $A(1/\zeta)=\zeta H(\zeta)$ near zero with $H$ holomorphic there. This condition is on the coefficient of the **differential system**; meromorphy of the entrywise composition $A(1/\zeta)$ alone is not that condition.

## Depends on

- [Fuchs system on the Riemann sphere in a fixed frame](fuchs-system-in-a-fixed-frame.md)
- [Chart Infty](../../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/the-riemann-sphere/chart-infty.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): apply the chain rule componentwise and multiply $A(1/\zeta)w(1/\zeta)$ by the derivative $-1/\zeta^2$. Multiplication of the transformed coefficient by $\zeta$ then gives $-A(1/\zeta)/\zeta$, which extends exactly under the stated factorization.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=149), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §4.4, p. 138, (4.112)–(4.113). For the derivative away from zero see pinned Mathlib [derivative of inversion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L56 "hasDerivAt_inv").
