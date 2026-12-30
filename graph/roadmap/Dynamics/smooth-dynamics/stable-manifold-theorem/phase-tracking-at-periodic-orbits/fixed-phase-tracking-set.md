# Fixed-phase exponential tracking set

Let $U$ be an open subset of $\mathbb R^n$ and let $f:U\to\mathbb R^n$ be any vector field on it. A pair $(t,x)\in\mathbb R\times U$ lies in the [flow domain](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow-domain.md) if some solution $\gamma$ of $\gamma'=f(\gamma)$ with $\gamma(0)=x$ exists on an open interval containing $0$ and $t$. The [maximal flow](../../../../Geometry/differential-geometry/differentiable-manifolds/integral-curves/integral-curves-of-vector-fields/maximal-mflow.md) $\Phi$ takes the value $\Phi(t,x)=\gamma(t)$ for one such solution $\gamma$, chosen for each pair $(t,x)$ in the flow domain, and $\Phi(t,x)=x$ outside it. Without uniqueness of solutions the values $\Phi(t,x)$ for different $t$ need not lie on one trajectory. Let $x_0\in U$ and put $q(t)=\Phi(t,x_0)$ for $t\in\mathbb R$.

For $\sigma=+1$ (forward) or $\sigma=-1$ (backward) and a phase $\theta\in\mathbb R$, the fiber $M^\sigma_\theta$ consists of the points $x\in U$ for which every time $t$ with $\sigma t\ge0$ gives a pair $(t,x)$ in the flow domain and, for some $c>0$,

$$\sup_{\sigma t\ge0}e^{c|t|}\,\|\Phi(t,x)-q(t+\theta)\|<\infty.$$

The intended case is a $C^1$ field with $q$ a nonconstant solution of period $T>0$, the phase being read modulo $T$. There solutions are unique, $\Phi(\cdot,x)$ is the trajectory through $x$, and the first condition says that it exists for all $t$ with $\sigma t\ge0$. The definition requires neither smoothness nor periodicity.

## Related topics

- [Asymptotic phase map and Winfree isochrons of a neural limit-cycle oscillator](../../../../Biology/mathematical-neuroscience/neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/asymptotic-phase-and-winfree-isochrons.md): the attracting-cycle phase map assigns a forward isochron to every point in its basin. Here the forward and backward sets are considered separately even when some transverse directions are unstable.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=331), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §12.3, pp. 320–321, (12.16)–(12.17), (12.21) and (12.23)–(12.24).
