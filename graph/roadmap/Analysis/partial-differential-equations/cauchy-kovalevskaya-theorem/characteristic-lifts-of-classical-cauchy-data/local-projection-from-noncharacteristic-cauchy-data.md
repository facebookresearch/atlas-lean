# Local projection from noncharacteristic Cauchy data

Consider $F(x,u(x),\nabla u(x))=0$, with $F$ smooth and with prescribed trace $u|_\Sigma=g$ on a smooth hypersurface $\Sigma\subset\mathbb R^n$, $n\ge2$, where $g$ is smooth. At $x_0\in\Sigma$, choose a compatible gradient $p_0$: it agrees with $dg$ on the tangent space by the Euclidean pairing and satisfies $F(x_0,g(x_0),p_0)=0$. For a local unit normal $\nu$, assume $F_p(x_0,g(x_0),p_0)\cdot\nu(x_0)\ne0$.

Near this chosen gradient the PDE determines the normal component of the initial gradient from its tangential component. Launch the characteristic trajectories from these lifted data. Their projection $(s,t)\mapsto x(s,t)$, with $s$ a surface parameter and $t$ characteristic time, is locally one-to-one with smooth inverse near $(s_0,0)$. Consequently, **if a $C^2$ solution with this initial gradient branch exists**, its value and gradient there are the ones read off from those trajectories. This need not be a global coordinate system or a unique choice among different compatible normal roots.

## Depends on

- [Value and gradient along a first-order characteristic](value-and-gradient-along-a-first-order-characteristic.md): this is the lifted system whose trajectories are projected.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): in a surface chart $s\mapsto\gamma(s)$, differentiate $u\circ\gamma=g\circ\gamma$. Thus $p\cdot\partial_{s_i}\gamma=\partial_{s_i}(g\circ\gamma)$ for every tangent coordinate; only the normal component remains to be chosen.
- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): write $p=\nabla_\Sigma g+\alpha\nu$. At the chosen root the derivative of $F$ with respect to $\alpha$ is $F_p\cdot\nu\ne0$. This gives a smooth local root, not a global choice of normal component.
- [Lipschitz Picard–Lindelöf flow confined to a ball](../../../complex-analysis/geometric-function-theory/loewner-equation/local-existence-and-uniqueness-for-the-chordal-l/picard-exists-ball-family-lipschitz.md): on a small closed ball the smooth characteristic vector field is bounded and Lipschitz, so the nearby lifted initial data have local trajectories on a common interval. Uniqueness in that ball follows by the Lipschitz estimate and Grönwall’s inequality.
- [Smooth dependence on initial data](../../../ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md): the local characteristic flow depends smoothly on its time and initial data. Composing with the lifted surface gives a smooth projected map.
- [Inverse function theorem](../../../calculus-in-normed-spaces/inverse-function-theorem.md): at $t=0$ the surface derivatives of the projection span $T_{x_0}\Sigma$. Its remaining derivative, $\partial_t x=F_p$, has nonzero normal component, so the full Jacobian is invertible.
- [Gronwall inequality in integral form](../../../ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): apply the integral inequality with zero initial difference to two trajectories for the same initial triple; reverse time for the backward interval.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=53), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.2.2, Cauchy data and transversality (2.2.2)–(2.2.4), p. 42; construction (a)–(d), pp. 43–44, and Remark 2.2.2(a)–(b), p. 44. The reconstruction is conditional here, as in the remark; no new existence theorem is attributed to the construction. The implicit-function, smooth-flow and inverse-function steps here justify Ivrii’s local projection; they do not verify that an arbitrary reconstructed function solves the PDE.
