# Noether's theorem for point symmetries of a mechanical Lagrangian

**Theorem (Noether 1918, mechanical case).** If a vector field $\xi$ on configuration space leaves a smooth Lagrangian $L(t, q, \dot q)$ invariant up to the total time derivative of a function $F(t, q)$, then $Q = \frac{\partial L}{\partial \dot q} \cdot \xi(q) - F(t, q)$ is constant along every solution of the Euler–Lagrange equations.

Setting. $I \subset \mathbb{R}$ is an open interval, $U \subset \mathbb{R}^n$ an open set, and $L : I \times U \times \mathbb{R}^n \to \mathbb{R}$, $(t, q, v) \mapsto L(t, q, v)$, is of class $C^2$. A solution is a $C^2$ curve $q : I \to U$ with

$$
\frac{d}{dt}\, \partial_v L\big(t, q(t), \dot q(t)\big) = \partial_q L\big(t, q(t), \dot q(t)\big).
$$

An infinitesimal symmetry with boundary term is a pair $(\xi, F)$ with $\xi : U \to \mathbb{R}^n$ of class $C^1$ and $F : I \times U \to \mathbb{R}$ of class $C^1$ such that, for all $(t, q, v)$,

$$
\partial_q L(t, q, v) \cdot \xi(q) + \partial_v L(t, q, v) \cdot D\xi(q)\, v = \partial_t F(t, q) + \partial_q F(t, q) \cdot v . \qquad (\ast)
$$

Claim. For every solution $q$, the function $Q(t) = \partial_v L(t, q(t), \dot q(t)) \cdot \xi(q(t)) - F(t, q(t))$ is constant on $I$. When $F = 0$ (a strict symmetry) the charge is $\partial_v L \cdot \xi$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate: $\dot Q = \big(\tfrac{d}{dt}\partial_v L\big) \cdot \xi + \partial_v L \cdot D\xi\, \dot q - (\partial_t F + \partial_q F \cdot \dot q)$. Replace the first term by $\partial_q L \cdot \xi$ using the Euler–Lagrange equation; then $(\ast)$ at $(t, q(t), \dot q(t))$ gives $\dot Q = 0$. Condition $(\ast)$ is the derivative at $s = 0$ of $L(t, \Phi_s(q), D\Phi_s(q) v)$ for the local flow $\Phi_s$ of $\xi$, required to equal the total derivative of $F$ along every curve; it is weaker than invariance of the action for all $s$, and it is exactly what the proof uses. Vector fields that also depend on $t$ add the term $\partial_v L \cdot \partial_t \xi$ on the left of $(\ast)$, with the same proof. The boundary term matters: for a free particle, $L = \tfrac12 m |v|^2$, the Galilean boost generator $\xi = t\, e$ satisfies the time-dependent condition only with $F = m\, e \cdot q$, and its charge $-m\, e \cdot (q - t \dot q)$ records the initial position. Worked cases: [rotations and angular momentum](angular-momentum-from-rotation-invariance.md); time translations give the [energy function](energy-function-conservation.md), whose conservation is proved directly because a time shift is not a point transformation of $U$. Related library material at the revision Atlas pins: the Hamiltonian version for affine symplectic actions (Souriau's moment map, `AffineSymplecticAction.noether` in [`PhyslibAlpha/ClassicalMechanics/MomentMap/Basic.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/ClassicalMechanics/MomentMap/Basic.lean#L414)), the invariance of the Euler–Lagrange equations under adding a total time derivative (`totalTimeDerivative_hasVarGradientAt_equivalence` in [`Physlib/ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/ClassicalMechanics/Lagrangian/TotalDerivativeEquivalence.lean#L272)), and the Noether identity for the Dirac current in the formal QED jet algebra (`current_conservation` in [`PhyslibAlpha/Particles/QED/CurrentCoupling.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/PhyslibAlpha/Particles/QED/CurrentCoupling.lean#L151)). The converse direction and Noether's second theorem on infinite-dimensional symmetry groups are not claimed.

## Sources

- E. Noether, "Invariante Variationsprobleme", Nachrichten von der Gesellschaft der Wissenschaften zu Göttingen, Mathematisch-Physikalische Klasse 1918, 235–257. https://eudml.org/doc/59024
- E. Noether, "Invariant variation problems", English translation by M. A. Tavel, Transport Theory and Statistical Physics 1 (1971), 186–207; arXiv:physics/0503066v3. https://doi.org/10.1080/00411457108231446
- Y. Kosmann-Schwarzbach, *The Noether Theorems: Invariance and Conservation Laws in the Twentieth Century*, translated by B. E. Schwarzbach, Springer, 2011. https://doi.org/10.1007/978-0-387-87868-3
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Graduate Texts in Mathematics 60, Springer, 1989, Chapter 4. https://doi.org/10.1007/978-1-4757-2063-1
