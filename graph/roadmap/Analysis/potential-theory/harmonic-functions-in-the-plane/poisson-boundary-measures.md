# Boundary measures and bounded harmonic functions on the disk

Let $D=\{z\in\mathbb C:|z|<1\}$, let $\sigma$ be the Lebesgue (arclength) measure on the unit circle $S^1$, of total mass $2\pi$, and let $P_z(\zeta)=(1-|z|^2)/|\zeta-z|^2$ for $z\in D$ and $\zeta\in S^1$ be the Poisson kernel. For a complex Borel measure $\mu$ on $S^1$ and $f\in L^1(S^1,\sigma;\mathbb C)$, put

$$P\mu(z)=\int_{S^1}P_z(\zeta)\,d\mu(\zeta),\qquad Pf(z)=\frac1{2\pi}\int_{S^1}P_z(\zeta)\,f(\zeta)\,d\sigma(\zeta).$$

The map $\mu\mapsto P\mu$ is a linear isomorphism from the space of complex Borel measures on $S^1$ onto the space of harmonic functions $h$ on $D$ such that

$$\sup_{0\le r<1}\int_{S^1}|h(r\zeta)|\,d\sigma(\zeta)<+\infty,$$

and it induces an affine bijection from the finite positive Borel measures on $S^1$ onto the nonnegative harmonic functions on $D$. The map $f\mapsto Pf$ is an isometric linear isomorphism from $L^\infty(S^1,\sigma)$ onto the space of bounded harmonic functions on $D$ with the supremum norm. For every $f\in L^1(S^1,\sigma;\mathbb C)$, $Pf(r\zeta)\to f(\zeta)$ as $r\to1^-$ for almost every $\zeta\in S^1$; consequently every bounded harmonic function on $D$ is the Poisson integral of its almost-everywhere radial limit.

## Proof sketch

For continuous $g$ on $S^1$, $Pg(r\,\cdot)\to g$ uniformly as $r\to1^-$. The symmetry $P_{r\zeta'}(\zeta)=P_{r\zeta}(\zeta')$ and Fubini then give $\int g\,d\mu=\lim_{r\to1^-}\frac1{2\pi}\int_{S^1}P\mu(r\zeta)\,g(\zeta)\,d\sigma(\zeta)$, which proves injectivity, and the same symmetry gives $\int_{S^1}|P\mu(r\zeta)|\,d\sigma(\zeta)\le2\pi\|\mu\|$. Conversely, if $h$ satisfies the bound, the functionals $g\mapsto\int_{S^1}h(r\zeta)\,g(\zeta)\,d\sigma(\zeta)$ have a weak-star limit along a sequence $r_k\to1^-$ by the Banach–Alaoglu theorem, the Riesz representation theorem writes it as a complex measure $\mu$, and the Poisson formula for $w\mapsto h(r_kw)$ gives $h=P[\mu/2\pi]$. For nonnegative $h$, the mean value formula gives $\int_{S^1}|h(r\zeta)|\,d\sigma(\zeta)=2\pi h(0)$. For bounded densities, $\|Pf\|_\infty\le\|f\|_\infty$ because the kernel is positive with $\frac1{2\pi}\int_{S^1}P_z\,d\sigma=1$; the radial limits, by Fatou's theorem, give the reverse inequality, and dominated convergence in the Poisson formula for $h(r\,\cdot)$ gives surjectivity.

## Expansion

Derived here, not stated by the cited sources. Below, $T=S^1$ and $m=\sigma/(2\pi)$ is the **probability** arclength, in angle coordinates $dm=dt/(2\pi)$. For a finite complex Borel measure $\mu$ on $T$, the kernel and the transforms are

$$K_z(\xi)=\frac{1-|z|^2}{|\xi-z|^2},\qquad P\mu(z)=\int_T K_z\,d\mu,\qquad Pf=P(fm).$$

The Poisson transform is a linear bijection from these measures onto the complex harmonic functions $h$ on $D$ with $\sup_{0<r<1}\int_T|h(r\xi)|\,dm(\xi)<\infty$. Its inverse recovers the measure as the weak-star limit of $h(r\xi)\,dm(\xi)$ as $r\uparrow1$. Nonnegative harmonic functions correspond exactly to positive measures; the representing measure then has mass $h(0)$.

On densities $f\in L^\infty(T,m)$ the same transform is an isometric isomorphism onto the bounded complex harmonic functions on $D$ with the supremum norm. Its inverse in this case is the almost-everywhere radial trace. It is **not** in general possible to recover a finite measure from its almost-everywhere radial trace alone.

**What the kernel averages.** For $z=re^{i\theta}$ and $\xi=e^{it}$, the real part of $(\xi+z)/(\xi-z)$ is $K_z(\xi)$. Summing the two geometric series gives

$$K_{re^{i\theta}}(e^{it})=1+2\sum_{n\ge1}r^n\cos(n(t-\theta)).$$

The series converges uniformly in both angles for fixed $r<1$. Thus $K_z$ is positive by its quotient formula, has $m$-integral one by its constant Fourier coefficient, and $K_{r\eta}(\xi)=K_{r\xi}(\eta)$. For a real measure one can integrate the holomorphic quotient first and take its real part: the denominator is bounded away from zero for $z$ in each compact subdisk. This proves harmonicity, also for a complex measure by splitting it into real and imaginary parts. Equivalently the transform multiplies the $n$th circular Fourier coefficient by $r^{|n|}$; neither argument presupposes convergence of a boundary Fourier series at $r=1$.

If $f\in L^1(m)$ has a representative continuous at $\eta\in T$, then $Pf(z)\to f(\eta)$ as $z\to\eta$ **from any direction inside** $D$. Indeed, on a small arc around $\eta$, $|f-f(\eta)|$ is small and the kernel has mass at most one there. Off the arc $|\xi-z|$ is bounded below and $1-|z|^2\to0$, so the remaining integral is bounded by $o(1)\int_T|f-f(\eta)|\,dm$. For continuous $f$ this gives continuity on the closed disk and $Pf(r\,\cdot)\to f$ uniformly by compactness. Consequently a harmonic function continuous on the closed disk equals the Poisson integral of its trace: the two real components of the difference vanish by the boundary maximum principle.

**Why a measure, and why only one?** Symmetry and Fubini give, for $g\in C(T)$,

$$\int_T g(\eta)P\mu(r\eta)\,dm(\eta)=\int_T Pg(r\xi)\,d\mu(\xi)\longrightarrow\int_T g\,d\mu.$$

The kernels are bounded at fixed $r$ and the limit on the right uses *uniform* convergence. Thus the radial measures recover $\mu$ uniquely. Positivity and Fubini applied to $|\mu|$ give $\int_T|P\mu(r\eta)|\,dm(\eta)\le |\mu|(T)$. This bound is sharp even for complex measures: for each continuous complex $g$ with $\|g\|_\infty\le1$, the displayed limit gives $|\int g\,d\mu|\le\liminf_{r\uparrow1}\int_T|P\mu(r\eta)|\,dm(\eta)$. The supremum on the left is the total variation norm (the complex Riesz representation theorem). Thus the limit, the supremum over $r$, and $|\mu|(T)$ all agree. With unnormalised arclength $\sigma=2\pi m$, the radial integral instead tends to $2\pi|\mu|(T)$.

Conversely let $h$ satisfy the radial integral bound. Choose $r_j\uparrow1$. The functionals $g\mapsto\int_T gh(r_j\,\cdot)\,dm$ lie in a bounded ball of $C(T)^*$. That ball is weak-star compact by Banach–Alaoglu and metrizable there because $C(T)$ is separable. Pass to a subsequence and represent its limit by a finite complex measure $\mu$ by the Riesz representation theorem. For each fixed $z\in D$, test the *same* subsequence against the continuous function $K_z$. The closed-disk formula applied to $w\mapsto h(r_jw)$ says that its integral against the $j$th measure equals $h(r_jz)$. Hence $P\mu(z)=h(z)$. The preceding test against $g$ now gives convergence along **all** $r\uparrow1$. If $h\ge0$, its radial measures are positive with constant mass $h(0)$ by the circle mean formula. The limit is positive with that mass. The converse follows from $K_z>0$.

**What a radial limit sees.** Write $\mu=fm+\mu_s$ with $\mu_s\perp m$. At almost every $\eta$ the differentiation theorem for measures gives $|\mu_s|(I_s)/m(I_s)\to0$, and the Lebesgue-point theorem gives $\int_{I_s}|f-f(\eta)|\,dm/m(I_s)\to0$, where $I_s$ is the arc of angular radius $s$ about $\eta$. Thus the positive measure $\lambda=|\mu-f(\eta)m|$ has $\lambda(I_s)=o(m(I_s))$ there. To see why this suffices, fix $\epsilon>0$ and choose $0<\delta<\pi$ so $\lambda(I_s)\le\epsilon m(I_s)$ for $0<s\le\delta$. The radial kernel $k_r(s)=(1-r^2)/(1-2r\cos s+r^2)$ decreases for $0\le s\le\pi$. All positive superlevel sets of $(k_r-k_r(\delta))_+$ are concentric arcs of radius at most $\delta$. Integrating their measures in the level variable bounds the integral of this truncated kernel against $\lambda$ by $\epsilon\int K_{r\eta}\,dm=\epsilon$. The remainder costs at most $k_r(\delta)\lambda(T)\to0$. Hence $P\mu(r\eta)\to f(\eta)$ almost everywhere. A unit atom illustrates the distinction: its transform has radial limit zero off the atom and diverges at the atom, but its radial measures tend weak-star to the unit atom, not zero.

For $f\in L^\infty$, positivity gives $\|Pf\|_{\sup}\le\|f\|_\infty$; radial recovery gives the reverse inequality. If $h$ is bounded harmonic, it satisfies the radial integral bound, so it has a finite representing measure and therefore an almost-everywhere radial limit $f$ with $|f|\le\|h\|_{\sup}$. For each interior $z$, pass to the limit in $h(rz)=\int_T K_z(\xi)h(r\xi)\,dm(\xi)$ by dominated convergence. This yields $h=Pf$ and, by uniqueness, its measure is exactly $fm$. No singular part survives for a bounded harmonic function.

### Cayley coordinates: which positive harmonic functions have finite horizontal mass?

Let $H=\{x+iy:y>0\}$, $C(z)=(z-i)/(z+i)$ and $Q_z(t)=y/|z-t|^2$. The map $C:H\to D$ sends $i$ to zero and identifies the real line with $T\setminus\{1\}$. Given **nonnegative** harmonic $h$ on $H$, use the disk result on $h\circ C^{-1}$ and let $\lambda$ be its unique positive circle measure. Which part of that measure is lost if one simply parametrises the boundary by $t\in\mathbb R$?

The identities $1-|C(z)|^2=4y/|z+i|^2$ and $|C(t)-C(z)|^2=4|t-z|^2/((1+t^2)|z+i|^2)$ give $K_{C(z)}(C(t))=(1+t^2)Q_z(t)$; at the missing point $K_{C(z)}(1)=y$. Put $c=\lambda(\{1\})$, let $\rho$ be the pushforward of the rest of $\lambda$ by the inverse boundary map, and put $d\nu(t)=(1+t^2)\,d\rho(t)$. Splitting the integral gives

$$h(x+iy)=cy+\int_{\mathbb R} Q_{x+iy}(t)\,d\nu(t),\qquad c+\int_{\mathbb R}\frac{d\nu(t)}{1+t^2}=h(i).$$

Conversely $c\ge0$ and a positive Borel measure $\nu$ with this weighted integral finite yield the finite circle measure $c\delta_1+C_*((1+t^2)^{-1}\nu)$ and hence a nonnegative harmonic function. Reversing this correspondence proves uniqueness of the pair. The weight cannot be dropped. For $h=y$ the pair is $(1,0)$; for $h=1$ it is $(0,dt/\pi)$. The latter has no mass at the missing point but has infinite ordinary line mass.

At every fixed height $y>0$, $\int_{\mathbb R}Q_{x+iy}(t)\,dx=\pi$, by substituting $s=(x-t)/y$. By positivity and Tonelli, a finite integral of $h$ over **one** horizontal line forces $c=0$ and $\nu(\mathbb R)<\infty$. Conversely these two conditions give $\int_{\mathbb R}h(x+iy)\,dx=\pi\nu(\mathbb R)$ at **every** height. For example $\nu=\delta_0$, $c=0$ give $h=y/(x^2+y^2)$, with slice mass $\pi$ and zero vertical limit away from zero.

To recover a finite $\nu$ in this case, test a slice against $g\in C_c(\mathbb R)$ and use Fubini:

$$\frac1\pi\int_{\mathbb R} g(x)h(x+iy)\,dx=\int_{\mathbb R}U_y g(t)\,d\nu(t),\qquad U_y g(t)=\frac1\pi\int_{\mathbb R}\frac{y\,g(t+s)}{s^2+y^2}\,ds.$$

Here $U_yg\to g$ uniformly: on $|s|<\delta$ use uniform continuity of $g$, and the normalised mass outside is at most $2y/(\pi\delta)$. Thus the normalised slice measures converge to $\nu$, not merely along a subsequence. The same holds on $C_0$ by density and the common mass bound. The **unscaled** measures $h(x+iy)\,dx$ tend to $\pi\nu$. For bounded boundary *densities* the distinction is reversed: probability arclength pulls back to $dt/[\pi(1+t^2)]$ by $|C'(t)|=2/(1+t^2)$, so $Uf(z)=\pi^{-1}\int Q_z(t)f(t)\,dt$. This is not the bare measure transform. For the continuous data vanishing at infinity in E.25, the boundary datum pulls back to a continuous function on the circle by assigning zero at $1$. Disk Dirichlet then gives continuity on the compactified closed half-plane, decay as $|z|\to\infty$, and uniqueness in that decay class by transport. This covers the exercise's additional integrability hypothesis without needing it. Without growth control even zero data do not imply uniqueness: $\Im z$ vanishes on the real axis.

Positivity matters in the converse. For a finite complex measure $\mu$ the forward transform still has $\int|\int Q_{x+iy}\,d\mu|\,dx\le\pi|\mu|(\mathbb R)$ at every height, and the same continuous-test recovery holds. But $h(z)=\Im(e^{-z^2})=-e^{y^2-x^2}\sin(2xy)$ is nonzero and harmonic, with zero boundary values. On $0<y\le1$, $|h(x+iy)|\le e\,e^{-x^2}$, so the absolute slice integrals are uniformly bounded there and tend to zero as $y\downarrow0$ by dominated convergence. Recovery would force any finite representing measure to be zero. Thus even an **absolute** bound on a low strip does not give the signed inverse; this example makes no such assertion about an all-height bound.

### Transport to a Jordan boundary

Let $\Omega$ be the bounded domain inside a Jordan curve and fix $a\in\Omega$. Choose a Riemann map $\phi:D\to\Omega$ with $\phi(0)=a$. **Carathéodory's boundary theorem** gives a homeomorphism $\bar D\to\bar\Omega$ extending this very map. Write $b:T\to\partial\Omega$ for its boundary restriction. A homeomorphism of the interiors alone does not supply $b$.

Set $\omega_a=b_*m$ and $K^a_x(y)=K_{\phi^{-1}(x)}(b^{-1}(y))$. A nonnegative harmonic $u$ has the unique representation $u(x)=\int_{\partial\Omega}K^a_x\,d\nu$ with $\nu$ positive and $\nu(\partial\Omega)=u(a)$. Indeed $u\circ\phi$ is harmonic and positive, so push its representing measure forward by $b$; pullback by $b$ proves uniqueness. For bounded complex harmonic $u$, the unique measure is instead $F\omega_a$ with $\|F\|_{L^\infty(\omega_a)}=\|u\|_{\sup}$, where $F(b(\xi))$ is the limit of $u(\phi(r\xi))$ for $m$-almost every $\xi$. Conversely each such boundary class gives a bounded harmonic function by the integral, using harmonicity under composition with $\phi^{-1}$. These are the Martin and Poisson boundary representations here; $\omega_a$ is harmonic measure at the chosen pole, **not** presumed Euclidean arclength on the curve. If the datum is continuous, pull it back by $b$, extend on the disk and compose with the inverse **on the closures**. This gives the unique pointwise continuous Dirichlet solution, not just an almost-everywhere trace. No smooth boundary, normal approach on the curve, or boundary derivative of $\phi$ was used.

## Depends on

- [The open unit disk](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [The spaces of almost-everywhere classes, including the essential-supremum norm](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [Boundary maximum for harmonic functions](../maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Weak-star compactness of polars](../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md) (or apply the real theorem to both components)
- [Almost every point is a Lebesgue point](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-points-almost-everywhere/ae-tendsto-average-norm-sub.md)
- [Normalized Riemann mapping theorem](../../complex-analysis/geometric-function-theory/riemann-mapping-theorem/riemann-mapping-normalized.md)
- [Holomorphic changes of variable preserve harmonicity](../comp-analytic-at.md)

## Sources

- F. Paulin, [*Compléments de théorie spectrale et d’analyse harmonique* (2018–2019), §2.2](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=87), pp. 87–95, formulas (19)–(23) and Theorems 2.1, 2.4–2.5.
- [Same notes, §2.3](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=101): Carathéodory and continuous Dirichlet, pp. 101–102; the finite-measure representation, pp. 103–104; the positive Jordan representation, p. 105; the bounded-density representation and Fatou statement, pp. 106–107; the bounded Jordan representation, p. 107 to the top of p. 108. Theorems 2.13 and 2.15, with Fatou's theorem 2.16 and its consequence on p. 107, are the statement above, in Paulin's normalisation: arclength $\sigma=2\pi m$ for densities and **no** factor in front of a measure integral. The notes invoke the boundary homeomorphism and admit Fatou's radial theorem; the differentiation and arc argument above is a proof of the a.e. density assertion, not an assertion about arbitrary approaches.
- [Paulin, E.25](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=92) (p. 92, solution pp. 133–135) gives the half-plane kernel and the continuous Dirichlet formula with decay at infinity. [E.63(2)](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_magistere2.pdf#page=156) (p. 156, solution pp. 209–210) asks for the finite positive measure correspondence under a uniform bound on low horizontal slices. On p. 210 the weak limit in (c) is **unscaled**, hence equals $\pi\nu$, not $\nu$; the final division by $\pi$ reflects this. The translated Dirichlet identity used in (d) needs decay of the translate, not proved there. The argument above obtains the representation from the disk measure first, then deduces the one-height criterion and the full weak limit. It does not use that identity or infer preservation of total mass from vague convergence.
