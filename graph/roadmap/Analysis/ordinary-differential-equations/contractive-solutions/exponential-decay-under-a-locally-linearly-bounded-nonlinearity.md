# Exponential decay under a locally linearly bounded nonlinear perturbation

Consider $x'=A(t)x+g(t,x)$ in $\mathbb R^n$, starting at $x(0)=x_0$. Here $|\cdot|$ is Euclidean length and $\|\cdot\|$ is its induced matrix norm. Here $A:[0,\infty)\to\mathbb R^{n\times n}$ is continuous. Assume $g$ is continuous on the forward region $t\ge0$, $|x|<\delta$, where $0<\delta\le\infty$. Assume local forward existence and the compact-set continuation property there: a solution extends past a finite terminal time if its time–state graph stays in a compact subset of the field’s domain. Write $\Phi(t,s)$ for the principal matrix of $y'=A(t)y$, normalized by $\Phi(s,s)=I$. Suppose there are $C,\alpha>0$ and $b_0\ge0$ with

$$\|\Phi(t,s)\|\le Ce^{-\alpha(t-s)}\quad(t\ge s\ge0),\qquad |g(t,x)|\le b_0|x|\quad(t\ge0,\ |x|<\delta).$$

If $Cb_0<\alpha$, there is a constant $D>0$ such that for each $|x_0|<\delta/C$ every maximal forward solution from $x_0$ is defined for all $t\ge0$ and satisfies

$$|x(t)|\le D e^{-(\alpha-Cb_0)t}|x_0|\qquad(t\ge0).$$

The first bound is uniform in **both** times, not only a decay statement from the initial time zero. The second compares the perturbation at $x$ with the size of $x$; it is not a Lipschitz bound between arbitrary states.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): apply the identity initial matrix at each starting time for the unperturbed linear equation.
- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): use the operator norm induced by the state norm.
- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md): the perturbation estimate is required only in the open ball; for infinite radius it holds throughout the state space.

## Proof depends on

- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md): on an interval where $|x|<\delta$, regard $g(r,x(r))$ as the inhomogeneous term. The kernel is $\Phi(t,r)$ for every $0\le r\le t$.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): bound the norm of that integral by the integral of the norms, and apply the two stated bounds to the integrand.
- [Gronwall inequality in integral form](../existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md): with $y(t)=e^{\alpha t}|x(t)|$ one obtains $y(t)\le C|x_0|+Cb_0\int_0^t y(r)\,dr$. The resulting bound loses $Cb_0$ from the unperturbed decay rate. In particular, before a first exit one has $|x(t)|\le C|x_0|<\delta$, excluding an exit by continuity.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md): the time interval up to a finite endpoint times the closed state ball is compact in finite dimensions.
- [Solutions of locally Lipschitz ODEs that leave every compact set](../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-maximal-solution-exit-compact.md): apply the assumed continuation property on the compact set $[0,T]\times\overline B(0,C|x_0|)$ at a hypothetical finite terminal time $T$. The linked theorem supplies this property in the continuous, locally state-Lipschitz IVP setting; the size bound alone does not supply it.

## Related topics

- [Lyapunov's indirect method (linearized stability), conditional decay form](../stability-and-bifurcation/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md): the autonomous linearization criterion begins with a Hurwitz Jacobian. Here one instead assumes a two-time estimate on a possibly time-dependent linear evolution and a prescribed local size bound.
- [Spectral separation bound for a normal linear ODE](norm-sub-le-exp-of-is-star-normal.md): this compares two solutions of a single constant normal system, not the decay of a solution of a nonlinear perturbation.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=112), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §3.7, Theorem 3.26 and (3.165)–(3.168), p. 101. The text refers to the weighted variation-of-constants and Grönwall proof of [Theorem 3.20, pp. 97–98](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=108). For local continuation, see §2.6, Corollaries 2.15–2.16, pp. 52–53.
