# Conductivity from a single Poisson temperature field

In a bounded smooth domain $\Omega\subset\mathbb R^d$, assume a steady source-heating model: flux is $-a\nabla u$ and its divergence equals the prescribed power density $f$. The temperature $u$ is measured throughout the domain; the scalar conductivity $a$ is not measured, even on the boundary. Assume $u$ is smooth on a neighborhood of $\overline\Omega$, $u=0$ on $\partial\Omega$, $\partial_\nu u<0$ there for the outward normal $\nu$, and $f\in C(\overline\Omega)$ with $f\ge f_0>0$. We seek $a\in C(\overline\Omega)$ strictly positive everywhere with

$$-\operatorname{div}(a\nabla u)=f\quad\text{in distributions on }\Omega.$$

Let $\Phi_t(x)$ solve $\dot x=\nabla u(x)$ for $t\ge0$, and let $J_t(x)=\exp(\int_0^t\Delta u(\Phi_s x)\,ds)$. The following are equivalent:

1. Such a conductivity exists.
2. For some finite $T>0$, $q=\max_{\overline\Omega}J_T<1$.
3. At **every** critical point $x$ of $u$ one has $\Delta u(x)<0$.

No isolation, nondegeneracy or enumeration of the critical points is required. When these conditions hold the conductivity is unique and is given by the uniformly convergent integral

$$a(x)=\int_0^\infty f(\Phi_t x)J_t(x)\,dt.$$

At a critical point it equals $-f(x)/\Delta u(x)$. For any $T$ from condition 2, put $B_T=\max_{0\le t\le T,\,x\in\overline\Omega}J_t(x)$. Stopping at $NT$ gives uniform error at most $T\|f\|_\infty B_T q^N/(1-q)$.

**Residual certificate.** Suppose $b\in C(\overline\Omega)$ is any trial conductivity and $g=-\operatorname{div}(b\nabla u)$ is represented by a continuous function on the closure. On realizable data,

$$\left\|b/a-1\right\|_\infty\le\left\|(g-f)/f\right\|_\infty.$$

The constant one is sharp. For a second temperature $v\in C^2(\overline\Omega)$, conductivity $b\in C^1(\overline\Omega)$ and source $f_v=-\operatorname{div}(b\nabla v)$, this yields

$$\left\|b/a-1\right\|_\infty\le\frac{\|f_v-f\|_\infty+\|b\|_\infty\|\Delta(v-u)\|_\infty+\|\nabla b\|_\infty\|\nabla(v-u)\|_\infty}{f_0}.$$

This controls reconstruction by $C^2$ temperature errors with the displayed coefficient bounds; it is not a $C^1$ stability assertion. Even for fixed source one on a ball and smooth conductivities between one and two, $C^1$ convergence of the temperatures need not recover the conductivity at the center if no common bound on conductivity derivatives is imposed.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md): in this isotropic source model the weak equation means $\int_\Omega a\nabla u\cdot\nabla\psi=\int_\Omega f\psi$ for every smooth compactly supported $\psi$. This form does not differentiate the unknown continuous $a$. The measured $u$ is already given, with its boundary value. The proof uses no Dirichlet or flux data for $a$.

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../../ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md): put $X=\nabla u$. Extend this smooth field using a cutoff, unchanged on a neighborhood of the compact closure, to a globally Lipschitz smooth field on $\mathbb R^d$. Local ODE existence and uniqueness, iterated using its bounded size, give a complete flow there; the strict inward boundary sign keeps every forward trajectory starting in $\overline\Omega$ in the closure and in the interior for positive time. Indeed in any local smooth defining function (negative inside), the derivative along the field is strictly negative near the boundary point; a first exit from the interior would have nonnegative derivative, and a boundary start enters immediately. All forward values used below are independent of the extension.

For clarity, the flow Jacobian is $J_t$. On a bounded time interval an initial perturbation $h$ changes the solution by at most $e^{L|t|}|h|$ by applying the [Gronwall inequality in integral form](../../../ordinary-differential-equations/gronwall-inequality/gronwall-inequality-integral-form.md) to the difference of the two integral ODEs, with $L=\|DX\|_\infty$ for the cutoff extension (reverse time for $t<0$). Subtraction of the linearized integral equation gives $\Phi_t(x+h)-\Phi_t(x)=M_t h+O_t(|h|^2)$ by Taylor's formula for $X$ and the same inequality, where $M_0=I$ and $M'_t=DX(\Phi_t x) M_t$. Indeed on $|t|\le S$ the integrated Taylor remainder is at most $S\|D^2X\|_\infty e^{2LS}|h|^2/2$ before the last Gronwall factor $e^{LS}$. These bounds are uniform in $x$ on that time interval, and the linear integral equation gives continuous dependence of $M_t$ on $x$. The group law and the inverse flow give invertibility of $M_t$; differentiating its determinant by multilinearity gives $(\det M_t)'=(\operatorname{tr}DX)(\Phi_t x)\det M_t$. Since $\operatorname{tr}DX=\Delta u$ along these trajectories, $\det M_t=J_t>0$. In particular $J_{s+t}(x)=J_s(x)J_t(\Phi_s x)$.

**Weak transport identity.** For continuous $b,g$ on the closure, $-\operatorname{div}(bX)=g$ is equivalent to

$$b(\Phi_t x)J_t(x)=b(x)-\int_0^t g(\Phi_s x)J_s(x)\,ds\qquad(t\ge0).$$

To see necessity, fix a smooth test $\psi$ compactly supported in $\Omega$ and put $\psi_t=\psi\circ\Phi_{-t}$ on the extended space, with $\psi$ extended by zero. Its support at any finite positive time is a compact subset of $\Omega$; locally in time all supports lie in one such compact set. It satisfies $\partial_t\psi_t=-X\cdot\nabla\psi_t$, by the group law. By [Change of variables on an injective differentiable image](../../../real-functions/multivariable-calculus/change-of-variables-on-an-injective-differentiable-image.md), $\int_\Omega b(y)\psi_t(y)\,dy=\int_\Omega b(\Phi_t x)\psi(x)J_t(x)\,dx$: the left integrand is supported in $\Phi_t(\operatorname{supp}\psi)\subset\Phi_t(\Omega)$. The same applies with $g$ in place of $b$. Its derivative is $-\int bX\cdot\nabla\psi_t=-\int g\psi_t$, without differentiating $b$. The use of $C^1$ tests is justified even if one has only established $C^1$ dependence so far: mollification inside the compact support approximates in $C^1$. Integration in time and change of variables back give the displayed identity against every $\psi$. Both sides are continuous in $x$, so it holds in the interior and then on its closure. Conversely integrate the identity against $\psi$, change variables forward and differentiate at zero using the same test derivative to recover the weak equation.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): suppose a positive continuous $a$ realizes the data. Along each flow line $A(t)=a(\Phi_t x)J_t(x)$ has continuous derivative $-f(\Phi_t x)J_t(x)$ by the transport identity, including when the trajectory is stationary. Dividing by the positive $A(t)$ and integrating gives

$$J_t(x)=\frac{a(x)}{a(\Phi_t x)}\exp\!\left(-\int_0^t (f/a)(\Phi_s x)\,ds\right)\le\frac{\max a}{\min a}e^{-tf_0/\max a}.$$

A sufficiently large finite $T$ thus contracts the Jacobian uniformly. At a critical point $J_T=e^{T\Delta u}$, so condition 2 implies condition 3. Conversely the compact critical set lies in the interior. By continuity, condition 3 gives a neighborhood on which $\Delta u\le-\kappa<0$ uniformly. Such a set of critical points is nonempty: $u=0$ at the boundary, is positive just inside by the inward derivative, and attains a positive interior maximum. On the closed complement of the neighborhood $|\nabla u|\ge m>0$ if that complement is nonempty. Along any forward orbit $du(\Phi_t x)/dt=|\nabla u|^2$; the total time outside the neighborhood is therefore at most $(\max u-\min u)/m^2$. Consequently $\int_0^t\Delta u(\Phi_s x)ds\le-\kappa t+C$ uniformly, with $C$ equal to this time bound times $\|\Delta u\|_\infty+\kappa$ (or zero when the complement is empty). This proves condition 2 from the critical-point test.

Under condition 2 the cocycle bounds $J_{jT+s}\le q^j B_T$ for $j\ge0$, $0\le s\le T$. Summing the tail geometric series proves the error bound and uniform convergence. The integral defines a continuous strictly positive $a$ on the compact closure, since $f>0$, $J_0=1$ and the finite-time integrands are continuous. Splitting at $t$ and using the cocycle gives exactly the transport identity for $a,f$, hence condition 1. For any other continuous solution the terminal contribution at $NT$ vanishes uniformly since the solution is bounded and $J_{NT}\le q^N$. This proves uniqueness, and evaluating the integral along a stationary orbit gives the critical-point value.

The same argument, without positivity of the trial $b$ or its source $g$, gives $b(x)=\int_0^\infty g(\Phi_t x)J_t(x)dt$. Upon dividing by the formula for $a$, the ratio $b/a$ is a weighted average of $g/f$ with positive weights of total mass one after normalization. This proves the residual bound; $b=(1+\eta)a$ with constant $\eta>0$ attains it. For the second temperature, $g=f_v+\operatorname{div}(b\nabla(v-u))$, giving the claimed $C^2$ estimate by the product rule.

To disprove the $C^1$ analogue on the unit ball in dimension $d\ge1$, set $a_\delta(r)=1+e^{-r^2/\delta^2}$, $a_0\equiv1$, and $u_\delta(r)=\int_r^1 s/(d a_\delta(s))\,ds$. These functions are smooth through the center (the integral is a smooth function of $r^2$). Their zero boundary values and strictly inward gradients hold, and $a_\delta\nabla u_\delta=-x/d$ identically, so the source is one. The gradient difference from $u_0=(1-r^2)/(2d)$ is bounded by $r e^{-r^2/\delta^2}/d\le\delta/d$; integrating radially bounds the temperature difference by $\delta^2/(2d)$. Nevertheless $a_\delta(0)=2$ while $a_0(0)=1$. This is a failure at an actual interior point for uniformly elliptic, realizable data, not a perturbation that violates the range criterion.

## Related topics

- [Weak solvability of the isotropic conductivity Dirichlet problem](../../elliptic-rigidity-extrema-and-inverse-problems/inverse-conductivity-problem/conductivity-equation-dirichlet-problem.md): this is the forward, source-free Dirichlet problem with given conductivity; the inverse data here specify one internal temperature and a positive source.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.5, (1.4.10)–(1.4.11), printed pp. 18–19, for conductive flux and source-free heat balance; §2.1.4, (2.1.6)–(2.1.7), printed p. 29, for the elementary characteristic calculation in two independent variables. Positive internal heating is a model assumption here. The inverse criterion, weak transport identity, reconstruction at all points, stability certificate and instability example are deductions here.
