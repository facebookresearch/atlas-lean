# Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point

Let $\Omega \subseteq \mathbb{C}$ be open, let $z_0 \in \Omega$, and let $f$ be holomorphic on $\Omega \setminus \{z_0\}$. Suppose $f$ is bounded on $\Omega \setminus \{z_0\}$. Then there is a holomorphic function $F$ on $\Omega$ with $F = f$ on $\Omega \setminus \{z_0\}$; that is, $z_0$ is a removable singularity of $f$.

## Proof sketch

Take a closed disc $\overline{D}$ centred at $z_0$ inside $\Omega$, with boundary circle $C$. Fix $z \in D$ with $z \ne z_0$. Cauchy's theorem for a multiple keyhole contour, which omits small circles about $z$ and $z_0$, gives $f(z) = \frac{1}{2\pi i}\int_C \frac{f(\zeta)}{\zeta - z}\,d\zeta - \frac{1}{2\pi i}\int_{\gamma_\varepsilon} \frac{f(\zeta)}{\zeta - z}\,d\zeta$, where $\gamma_\varepsilon$ is the circle of radius $\varepsilon$ about $z_0$. Since $f$ is bounded, the second integral is $O(\varepsilon)$ and so vanishes as $\varepsilon \to 0$. The first integral is a Cauchy-type integral over a circle, so it defines a holomorphic function on $D$, which extends $f$.

## Expansion

A good expansion of this node links each result it uses: Holomorphic function; Topology induced by a metric; Cauchy integral formula on a disc; Cauchy's theorem for a multiple keyhole contour: if $f$ is holomorphic on an open set containing a closed disc with finitely many disjoint open subdiscs of its interior removed, then the integral of $f$ over the outer circle equals the sum of its integrals over the inner circles, all positively oriented; For a function $\varphi$ continuous on a circle $C$, the Cauchy-type integral $z \mapsto \int_C \varphi(\zeta)/(\zeta - z)\,d\zeta$ is holomorphic on the complement of $C$, in particular on the open disc bounded by $C$; Estimate for contour integrals: $\left|\int_\gamma f(z)\,dz\right| \le \sup_{z \in \gamma} |f(z)| \cdot \operatorname{length}(\gamma)$ for $f$ continuous on a piecewise-smooth curve $\gamma$ in $\mathbb{C}$.

## Sources

- Elias M. Stein and Rami Shakarchi, Complex Analysis, Princeton Lectures in Analysis, vol. 2, Princeton University Press, 2003.
