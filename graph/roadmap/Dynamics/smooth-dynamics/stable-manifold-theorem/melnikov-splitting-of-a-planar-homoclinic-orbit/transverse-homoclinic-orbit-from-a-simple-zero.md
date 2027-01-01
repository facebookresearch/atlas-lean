# A simple Melnikov zero gives a transverse homoclinic orbit of the return map

Let a smooth planar autonomous field have a nonconstant homoclinic trajectory to a hyperbolic saddle. Perturb the field smoothly by $\varepsilon g(\tau,x,\varepsilon)$, periodic of period $2\pi$ in $\tau$, with $\dot\tau=1$. Suppose the homoclinic Melnikov function at a regular base point satisfies $M_a(t_*)=0$ and $M_a^{\prime}(t_*)\ne0$, where the derivative is in the forcing phase offset. For every sufficiently small **nonzero** $\varepsilon$, the fixed-phase return map has a transverse homoclinic orbit to the fixed point of the continued saddle periodic orbit. At a point of this orbit distinct from the fixed point, the stable and unstable curves cross with different tangent lines. This is a sufficient condition.

## Depends on

- [Signed displacement of the unstable and stable branches on a normal line](signed-displacement-of-the-two-branches.md)
- [Homoclinic Melnikov integral with a phase shift](homoclinic-melnikov-integral.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)

## Proof depends on


- [The homoclinic Melnikov integral is the first variation of signed splitting](first-variation-of-the-homoclinic-displacement.md): the unperturbed branches coincide. Divide their signed displacement by $\varepsilon$ before applying an implicit-function argument; its limiting value is the Melnikov function, rather than the identically zero unperturbed displacement.
- [Changing the base point translates the forcing phase and rescales the integral](change-of-base-point-along-the-loop.md): variation along the unperturbed branch in a fixed section corresponds to a translation of phase with a nonzero multiplier, so simplicity is a transverse zero in the section parameter.
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md): a simple zero of the regularized displacement persists. For nonzero perturbation size, a simple intersection zero of the normal graph difference means the stable and unstable tangent lines are distinct.
- [Fixed-phase slices give the stable and unstable sets of the return map](stable-sets-in-a-fixed-phase-section.md)
- [Smooth section branches are local graphs along the normal lines](normal-graphs-of-the-section-branches.md)
- [The reduced signed displacement extends differentiably to zero perturbation](reduced-splitting-extension-at-zero.md)

## Expansion

Establish that the actual stable and unstable branches in the fixed-phase section admit jointly $C^2$ parametrizations agreeing with the unperturbed homoclinic arc at zero perturbation. Obtain the parameter-dependent local manifolds of the continued saddle periodic orbit as in Theorem 12.10, p. 321, and transport the corresponding local tails by the finite-time flow to a neighborhood of the chosen regular point. The section and normal-graph lemmas then give the graph construction at that point, and the reduced-displacement lemma gives its differentiable extension at parameter zero.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=348), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §13.3, Theorem 13.4, p. 337, with (13.13), (13.21)–(13.23) and the reduced-displacement argument recalled on p. 336 from §12.4, p. 323.
