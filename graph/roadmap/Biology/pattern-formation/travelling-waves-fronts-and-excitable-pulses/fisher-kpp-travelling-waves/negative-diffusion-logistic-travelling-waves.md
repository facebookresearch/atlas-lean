# Smooth monotone travelling waves of a logistic equation with sign-changing aggregation diffusivity

This page covers the main existence result of Li, van Heijster, Marangell and Simpson (2020) for a reaction-diffusion equation whose diffusivity becomes negative at intermediate densities (forward-backward diffusion modelling aggregation of grouped cells).

**Model.** For $U = U(x,t)$ with $x \in \mathbb{R}$, $t \ge 0$, consider

$$\frac{\partial U}{\partial t} = \frac{\partial}{\partial x}\Big( D(U) \frac{\partial U}{\partial x} \Big) + R(U), \qquad R(U) = \lambda U (1 - U),$$

$$D(U) = D_i (1 - 4U + 3U^2) + D_g (4U - 3U^2),$$

with proliferation rate $\lambda > 0$ and diffusivities of isolated and grouped agents satisfying $D_i > 4 D_g > 0$. This $D$ arises as the continuum limit of a lattice model of isolated and grouped agents (Johnston et al. 2017), here with equal proliferation rates and no death. Under $D_i > 4D_g$, $D$ is convex and

$$D(U) > 0 \ \text{on}\ [0,\alpha) \cup (\beta, 1], \qquad D(U) < 0 \ \text{on}\ (\alpha, \beta),$$

$$\alpha, \beta = \frac{2}{3} \mp \frac{\sqrt{D_i^2 + 4D_g^2 - 5 D_i D_g}}{3 (D_i - D_g)}, \qquad \tfrac13 < \alpha < \tfrac23 < \beta < 1 .$$

In particular $D(0) = D_i$ and $D(1) = D_g$.

**Theorem (Theorem 1 of the source).** For every speed

$$c \ge c^* := 2\sqrt{\lambda D_i}$$

the equation admits a travelling wave $U(x,t) = u(x - ct)$ whose profile $u$ is nonincreasing and nonnegative, with $u(z) \to 1$ as $z \to -\infty$ and $u(z) \to 0$ as $z \to +\infty$, and smooth in this sense: $u$ is $C^1$ and its flux $D(u)\,u'$ is differentiable at every $z \in \mathbb{R}$, with $(D(u)u')' + cu' + R(u) = 0$, also where $D(u) = 0$.

## Remarks

The source's claims beyond the statement above.

- "For $D_i>4D_g$, the thresholds of conditions (15) and (16) are ordered as $c^* > 2\sqrt{D'(\beta)R(\beta)}$." (Section 2.2, Lemma 2; display set inline)
- "Consequently, also for $2\sqrt{D'(\beta)R(\beta)}< c<c^*$ there exists a heteroclinic orbit connecting (1, 0) to (0, 0) passing through holes in the walls $(\alpha,0)$ and $(\beta,0)$ in system (12). However, these correspond to smooth travelling wave solutions of (2) with (3) and (5) that are not monotone and instead oscillate around 0." (Section 2.2)
- "That is, (2) with (3) and (5) do not support smooth travelling wave solutions for $0<c<2\sqrt{D'(\beta)R(\beta)}$." (Section 2.2)
- "The lower bound $c^*$ in Theorem 1 is often called the *minimum wave speed* as it represents the monotone nonnegative travelling wave solutions with the lowest wave speed (Murray 2002)." (Section 1)

The passage of the travelling-wave orbit through the singular lines $u = \alpha$ and $u = \beta$ ("holes in the wall") is justified in the source by appeal to canard theory for a regularised slow-fast system (Remark 2); the details are not written out there.

## Expansion

With $z = x - ct$ and $p = D(u)\, du/dz$ the wave equation becomes the singular system $D(u) u' = p$, $D(u) p' = -cp - D(u)R(u)$, singular on the lines $u = \alpha, \beta$. Rescaling the independent variable by $D(u)\, d\xi = dz$ gives the regular system

$$\frac{du}{d\xi} = p, \qquad \frac{dp}{d\xi} = -cp - D(u) R(u),$$

which has the same orbits but reversed orientation where $D < 0$. Its equilibria are $(0,0), (\alpha,0), (\beta,0), (1,0)$ with eigenvalues $\tfrac12\big(-c \pm \sqrt{c^2 - 4F(u)}\big)$, $F = (DR)'$. Lemma 1: $(1,0)$ and $(\alpha,0)$ are saddles; $(0,0)$ is a stable node iff $c \ge c^*$, and $(\beta,0)$ is a stable node iff $c \ge c_\beta$. Lemma 3: for $c \ge c^*$, the triangle bounded by $p = 0$, $u = \alpha$ and the line $p = -\tfrac{c}{2} u$ is positively invariant, because $c^2/4 \ge \lambda \sup_{(0,\alpha)} D(u)(1-u) = \lambda D_i$. Lemma 4 builds an analogous region through $(\beta,0)$, using $D_i > 4D_g$ to show the required speed is below $c^*$. Poincare-Bendixson then yields heteroclinic orbits $(1,0) \to (\beta,0)$, $(\alpha,0) \to (\beta,0)$ and $(\alpha,0) \to (0,0)$; reversing the middle one and concatenating gives the wave of the original equation.

When instead $D_i < 4D_g$ (so $D > 0$ on $[0,1]$), the same method only brackets the minimal speed: $2\sqrt{\lambda D_i} \le \hat c \le \sup_{u \in (0,1)} 2\sqrt{\lambda (1-u) D(u)}$ (Section 4.1, eq. (38)).

Statement prerequisites:

- [Fronts of speed $c$ exist exactly for $c$ at or above the minimal speed](exists-is-front-iff.md)
- [Every Fisher-KPP front speed is at least the minimal speed](two-mul-sqrt-le-of-is-front.md)

Proof prerequisites:

- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Sources

- Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, Travelling wave solutions in a negative nonlinear diffusion-reaction model, *J. Math. Biol.* 81 (2020), 1495–1522, <https://doi.org/10.1007/s00285-020-01547-1>, PMCID PMC7717045.
