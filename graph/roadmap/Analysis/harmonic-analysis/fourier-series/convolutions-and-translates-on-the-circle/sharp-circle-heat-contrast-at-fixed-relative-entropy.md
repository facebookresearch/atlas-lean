# Sharp circle heat contrast at fixed relative entropy

Fix $t>0$ and use probability arclength $dm=dx/(2\pi)$ on the circle of circumference $2\pi$. From a nonnegative density $f$ with $\int f\,dm=1$, evolve by the heat equation with unit diffusivity. The temperature is $S_tf=K_t*f$, with convolution relative to $m$ and

$$K_t(x)=1+2\sum_{n\ge1}e^{-tn^2}\cos(nx).$$

The input constraint is $D(f)=\int f\log f\,dm\le H$, with natural logarithms and $0\log0=0$. It is relative entropy against **uniform probability**, not a pointwise bound on $f$. Let $V_t(H)$ be the supremum of $\max S_tf-\min S_tf$ over those densities.

Set $F(x)=K_t(x)-K_t(x-\pi)$ and $\psi(\lambda)=\log\int e^{\lambda F}\,dm$. For $0<H<\infty$ there is exactly one $\lambda>0$ with $\lambda\psi'(\lambda)-\psi(\lambda)=H$. Then

$$V_t(H)=\psi'(\lambda),\qquad f_*(x)=\exp\{\lambda F(x)-\psi(\lambda)\}.$$

The maximizing densities, up to equality almost everywhere, are precisely the rotations of $f_*$. Their maximizing and minimizing temperature observations are antipodal. For $H=0$ only the constant density one is feasible, and the contrast is zero.

**Near equality.** For a given feasible $f$ choose $x,y$ where $S_tf$ is maximal and minimal. Let $d$ be their shorter angular distance and $\Delta=V_t(H)-\operatorname{osc}(S_tf)$. At fixed $t,H>0$,

$$\pi-d\le C_{t,H}\sqrt\Delta,\qquad \|f-f_*(\cdot-x)\|_{L^1(m)}\le C'_{t,H}\sqrt\Delta.$$

The proof gives an exact deficit identity, also valid for arbitrary observation points if their measured difference replaces the oscillation. No uniformity as $t$ or $H$ approaches an endpoint is asserted for these constants.

**Sharp limiting laws.** Write $M=F(0)$, $A=-F''(0)>0$, $\sigma^2=\int F^2\,dm$. For this fixed time,

$$V_t(H)=\sigma\sqrt{2H}+O_t(H^{3/2})\quad(H\downarrow0),\qquad M-V_t(H)\sim\frac{\pi A}{e}\,e^{-2H}\quad(H\to\infty).$$

In particular $M$ is the limiting contrast for arbitrarily concentrated inputs, not the contrast achieved at a finite entropy budget.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](t.md): all differences of points and all rotations are taken modulo $2\pi$. The heat multipliers follow by applying $\partial_x^2$ to $e^{inx}$ and solving the scalar time equation. At a fixed positive time the kernel series converges uniformly with every derivative, and defines an even real analytic function (it even converges on compact complex strips). Convolution with an integrable density therefore attains its extrema on the circle.

## Proof depends on

- [Weak maximum principle for the heat equation](../../../partial-differential-equations/heat-equation/exists-mem-parabolic-boundary-is-max-on.md): the kernel is strictly decreasing as a function of distance on $[0,\pi]$. To see this without inferring monotonicity from just its first Fourier coefficient, start heat flow with the smooth even densities $q_b=e^{b\cos x}/\int e^{b\cos x}dm$, $b>0$. Their spatial derivatives are nonpositive on $[0,\pi]$. The derivative of the heat solution solves the heat equation there, with value zero at both endpoints by reflection symmetry, so the maximum principle preserves its nonpositivity. For each fixed $b$ the smooth initial Fourier series and its derivatives converge up to time zero (integrate by parts in the coefficients). As $b\to\infty$ these inputs concentrate at zero: outside any fixed neighborhood the exponential is dominated by its values on a smaller neighborhood by an exponentially decaying factor. Consequently $K_t'*q_b\to K_t'$ uniformly by uniform continuity. Thus $K_t'\le0$ on $(0,\pi)$. Real analyticity and the nonzero first harmonic rule out constancy on any subinterval, and $K_t'<0$ there except possibly at isolated points. Also $F(x+\pi)=-F(x)$, and $F(x)=K_t(x)-K_t(\pi-x)$ on $[0,\pi]$. Hence $F$ is strictly decreasing there, with its unique circle maximum at zero. Its series $4\sum_{n\ge1,\ n\ {\rm odd}}e^{-tn^2}\cos(nx)$ gives $A=4\sum_{n\ge1,\ n\ {\rm odd}} n^2e^{-tn^2}>0$.
- [Gibbs variational principle](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/is-greatest-integral-sub-kl-div.md): for a pair of observation points put $F_{xy}(z)=K_t(x-z)-K_t(y-z)$ and $g_{xy}=e^{\lambda F_{xy}}/Z_d(\lambda)$. Here $Z_d=\int e^{\lambda F_{xy}}dm$ depends only on their shorter distance, by rotations and evenness. We first maximize this partition function, *before* selecting the multiplier for the entropy budget. Fix $\lambda>0$, let $u=e^{\lambda K_t}$ and $v=e^{-\lambda K_t}$, and write $Z_d=\int u(z)v(z-d)\,dm(z)$. The first function is even and strictly decreasing on $[0,\pi]$, the second even and strictly increasing. Pair the terms at $z=d\pm s$ in the derivative to obtain

$$Z'_d=\int_0^\pi [u(d-s)-u(d+s)]v'(s)\,\frac{ds}{2\pi}>0\quad(0<d<\pi).$$

Indeed $\cos(d-s)-\cos(d+s)=2\sin d\sin s>0$, and the cosine orders points oppositely to their shorter distances from zero. The bracket is positive and $v'$ is positive except at isolated interior points. At the antipode $Z'_\pi=0$ by symmetry and $Z''_\pi=-\int u'(z)v'(z-\pi)dm(z)<0$ by integration by parts; on each half-circle the two derivatives in the product have the same sign almost everywhere. Thus $\log Z_\pi-\log Z_d\ge c_{t,\lambda}(\pi-d)^2$ on the whole closed interval: the ratio has a strictly positive limit at $\pi$ and a positive minimum away from it.

For the antipodal pair $Z_\pi=e^{\psi}$. Differentiating the bounded exponential tilt gives its mean $\psi'$ and variance $\psi''>0$ (the tilt is positive and $F$ nonconstant). Its entropy $H(\lambda)=\lambda\psi'-\psi$ starts at zero and has positive derivative $\lambda\psi''$ for $\lambda>0$. It tends to infinity by the large-$\lambda$ calculation below. Thus for each stated budget there is a unique multiplier. Nonnegativity of relative entropy and the explicit tilt give the identity

$$\lambda\left[\psi'-\int F_{xy}f\,dm\right] = H-D(f)+D(f\,\|\,g_{xy})+\log Z_\pi-\log Z_d,$$

where $D(f\,\|\,g)=\int f\log(f/g)dm$. This follows by expanding the logarithm; each term on the right is nonnegative. Since $\int F_{xy}f\,dm=S_tf(x)-S_tf(y)$, the identity bounds every difference. For $x=0,y=\pi$ and $f=f_*$ all terms vanish. Hence the bound equals the maximum. Equality requires $d=\pi$ and $f=g_{xy}$ almost everywhere (relative entropy zero), so it gives exactly the rotations stated above. Their ordered maximizing pair is unique modulo a full turn: two such pairs would have the same tilted density, whose continuous representative has its unique maximum at $x$. Entropy zero relative to uniform likewise forces $f=1$.
- [Pinsker's inequality for probability measures](../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/of-real-two-mul-total-variation-dist-sq.md): for a maximizing and minimizing pair of an arbitrary feasible profile, the identity gives $D(f\,\|\,g_{xy})\le\lambda\Delta$ and $c_{t,\lambda}(\pi-d)^2\le\lambda\Delta$. Pinsker's inequality gives $\|f-g_{xy}\|_1\le\sqrt{2\lambda\Delta}$, since $\mathrm{TV}=\tfrac12\|f-g_{xy}\|_1$. Move $y$ to $x+\pi$ along an arc of length $\pi-d$. Differentiation of the normalized tilt along this arc bounds its derivative in $L^1$ by $2\lambda\|K_t'\|_\infty$: the logarithmic derivative is a bounded kernel derivative minus its tilted mean. Integration and the triangle inequality prove both stability estimates, including the case of a nonunique extremal pair for a nonoptimal input.

For small budgets, antipodal antisymmetry makes $\psi$ even. Since $F$ is bounded, Taylor expansion yields $\psi(\lambda)=\sigma^2\lambda^2/2+O_t(\lambda^4)$ and $\psi'(\lambda)=\sigma^2\lambda+O_t(\lambda^3)$, with $\sigma>0$. Thus $H=\sigma^2\lambda^2/2+O_t(\lambda^4)$ and the asserted small-budget expansion follows.

For large budgets use a representative interval $[-\pi,\pi]$. Near zero $M-F(x)=Ax^2/2+O_t(x^4)$; outside any small fixed neighborhood it is bounded below by a positive constant. In the integrals for the partition function and the mean deficit set $s=\sqrt\lambda\,x$. Near zero the integrands after removing $e^{\lambda M}$ are dominated respectively by $e^{-cs^2}$ and $C s^2 e^{-cs^2}$ when the second is weighted by $\lambda(M-F)$; the integrals away from zero are exponentially negligible even after this rescaling. Dominated convergence and the Gaussian integral then give

$$Z_\pi=\frac{e^{\lambda M}}{\sqrt{2\pi\lambda A}}(1+o(1)),\qquad \lambda(M-\psi')\longrightarrow\frac12.$$

The prefactor uses probability arclength; the second limit is the normalized Gaussian mean of $As^2/2$. Substitution gives $H(\lambda)=\tfrac12\log(2\pi\lambda A)-\tfrac12+o(1)$, proving divergence as used above. Eliminate $\lambda$ to obtain the stated high-budget deficit, with its constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=172), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.5.5, (4.5.18)–(4.5.22), printed p. 162, for complex Fourier conventions and orthogonality; §3.2.5, Theorem 3.2.3 and Corollary 3.2.4, printed pp. 112–113, for the heat maximum and minimum principles. The entropy-constrained optimizer on the circle, antipodal separation, deficit identity and stability and the two limiting laws are deductions here.
