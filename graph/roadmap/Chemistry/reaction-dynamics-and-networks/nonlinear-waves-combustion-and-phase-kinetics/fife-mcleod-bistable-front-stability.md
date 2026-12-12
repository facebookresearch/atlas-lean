# Fife–McLeod Global Stability of Bistable Fronts

A bistable reaction-diffusion equation has a traveling front that is unique up to translation, and every solution starting from front-like data converges exponentially fast and uniformly to a translate of that front.

Let $f \in C^1([0,1])$ satisfy $f(0)=f(a)=f(1)=0$ for some $a \in (0,1)$, $f<0$ on $(0,a)$, $f>0$ on $(a,1)$, $f'(0)<0$ and $f'(1)<0$. Consider the Cauchy problem

$$
u_t = u_{xx} + f(u), \qquad x \in \mathbb{R},\ t>0, \qquad u(x,0)=u_0(x),
$$

with $u_0$ piecewise continuous and $0 \le u_0 \le 1$ on $\mathbb{R}$.

(i) There exist a speed $c \in \mathbb{R}$ and a profile $U \in C^2(\mathbb{R})$ with $U'' + cU' + f(U)=0$, $U'<0$, $U(-\infty)=1$ and $U(+\infty)=0$. The pair is unique in the sense that $c$ is unique and $U$ is unique up to translation $U(\cdot) \mapsto U(\cdot + \xi_0)$. Moreover

$$
c \int_{\mathbb{R}} U'(\xi)^2 \, d\xi = \int_0^1 f(s)\, ds,
$$

so $c$ has the same sign as $\int_0^1 f(s)\,ds$ (and $c=0$ exactly when this integral vanishes).

(ii) If $\liminf_{x\to-\infty} u_0(x) > a$ and $\limsup_{x\to+\infty} u_0(x) < a$, then there exist constants $x_0 \in \mathbb{R}$, $K>0$ and $\omega>0$, depending on $f$ and $u_0$, such that for all $t \ge 0$

$$
\sup_{x \in \mathbb{R}} \left| u(x,t) - U(x - ct - x_0) \right| \le K e^{-\omega t}.
$$

## Context

This is the model theorem for propagation of a stable phase into a metastable one, for example a bistable autocatalytic front or an Allen–Cahn interface in a phase transformation. It shows that the front speed and shape are selected by the reaction alone, independently of the initial data.

## Depends on

None.

## Proof depends on

None.

## Expansion

Existence and uniqueness of $(c,U)$ follow from a phase-plane shooting argument for $U'' + cU' + f(U)=0$, using monotonicity in $c$ of the unstable manifold of $(1,0)$ and the stable manifold of $(0,0)$; the speed identity follows by multiplying by $U'$ and integrating. Convergence is proved with the comparison principle: one constructs sub- and supersolutions of the form $U(x - ct - \xi(t)) \pm q(t)$ with $q(t)$ decaying exponentially and $\xi(t)$ converging, which uses $f'(0)<0$ and $f'(1)<0$ to absorb the perturbation. A squeezing argument then traps the solution between two translates whose gap shrinks, and the spectral gap of the linearization about $U$ (zero is a simple eigenvalue with eigenfunction $U'$, the rest of the spectrum lies in a half-plane $\operatorname{Re}\lambda \le -\omega_0<0$) yields the exponential rate. Prerequisites are the comparison principle for semilinear parabolic equations on the line, the phase-plane connection lemma, and the spectral analysis of the linearized operator on bounded uniformly continuous functions.

## Sources

- [P. C. Fife and J. B. McLeod, The approach of solutions of nonlinear diffusion equations to travelling front solutions, Arch. Rational Mech. Anal. 65 (1977) 335–361](https://doi.org/10.1007/bf00250432)
