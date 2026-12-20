# Fixed-phase and whole-orbit exponential tracking sets

Let $\Phi$ be the flow of an autonomous vector field on an open subset of $\mathbb R^n$, and let $q(t)=\Phi(t,x_0)$ be a nonconstant periodic solution of period $T>0$ with orbit $\Gamma$. Fix a phase $\theta$ modulo $T$. For $\sigma=+1$ (forward) or $\sigma=-1$ (backward), define the fiber $M^\sigma_\theta$ to consist of the initial points $x$ for which the flow exists for all $\sigma t\ge0$ and, for some $c>0$,

$$\sup_{\sigma t\ge0}e^{c|t|}\,\|\Phi(t,x)-q(t+\theta)\|<\infty.$$

The corresponding whole-orbit set is $M^\sigma(\Gamma)=\bigcup_{0\le\theta<T}M^\sigma_\theta$. In contrast, $W^\sigma(\Gamma)$ asks only for existence on that half-line and $\inf_{z\in\Gamma}\|\Phi(t,x)-z\|\to0$ as $\sigma t\to+\infty$. Its definition picks neither a phase nor an exponential rate.

## Depends on

- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Maximal MFlow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md)
- [Euclidean space $\mathbb{R}^n$ for local stable and unstable sets](../e.md)

## Related topics

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md): the attracting-cycle phase map assigns a forward isochron to every point in its basin. Here the two tracking sets are considered separately even when some transverse directions are unstable.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=331), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, pp. 320–321, (12.16)–(12.17), (12.21) and (12.23)–(12.24).
