# Guckenheimer singular Hopf bifurcation with two slow variables

In the normal form of a slow-fast system with one fast and two slow variables near a fold, the equilibrium near the origin undergoes a singular Hopf bifurcation at a parameter distance of order $\varepsilon$ from the fold, with oscillation frequency of order $\varepsilon^{-1/2}$.

Let $\varepsilon > 0$ and consider Guckenheimer's normal form $\varepsilon \dot x = y - x^2$, $\dot y = z - x$, $\dot z = -\nu - a x - b y - c z$ with $(x,y,z) \in \mathbb{R}^3$ and real parameters $\nu, a, b, c$, and assume $a + c \ne 0$. Equilibria satisfy $y = x^2$, $z = x$ and $\nu + (a + c) x + b x^2 = 0$.

**Theorem (Guckenheimer, 2008).** Under the hypotheses above, there are $\rho, \nu_0, \varepsilon_0 > 0$ such that for $0 < \varepsilon < \varepsilon_0$ and $|\nu| < \nu_0$ the system has exactly one equilibrium with $|x| < \rho$, and this equilibrium undergoes a transversal Andronov-Hopf bifurcation at

$$
\nu_H(\varepsilon) = -\frac{\varepsilon\, a (a + c)}{2} + O(\varepsilon^2), \qquad \omega_H = \varepsilon^{-1/2}\big(1 + O(\varepsilon)\big) ,
$$

where $\pm i\omega_H$ are the critical eigenvalues and the third eigenvalue is $-(a + c) + O(\varepsilon)$. Guckenheimer computes the first Lyapunov coefficient as an expansion in powers of $\varepsilon^{1/2}$; where it is nonzero the bifurcation is nondegenerate and its sign gives the criticality. The mixed-mode oscillations described near such points need in addition a global return of trajectories to the fold region and are not part of this local statement.

## Depends on

None.

## Proof depends on

- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Equilibria of the normal form, their uniqueness near the origin when a + c is nonzero, and the characteristic polynomial at the equilibrium.
2. Hopf condition from the cubic characteristic polynomial, its location nu_H of order epsilon, the frequency of order epsilon^{-1/2} and transversality.
3. First Lyapunov coefficient in powers of epsilon^{1/2}; the separate global-return hypothesis needed for mixed-mode oscillations.

## Sources

- [J. Guckenheimer, *Singular Hopf bifurcation in systems with two slow variables*, SIAM J. Appl. Dyn. Syst. 7 (2008), 1355-1377](https://doi.org/10.1137/080718528)
