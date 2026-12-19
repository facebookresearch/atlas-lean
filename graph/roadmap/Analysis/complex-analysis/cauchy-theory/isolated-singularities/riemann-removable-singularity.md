# Riemann's theorem on removable singularities: a function holomorphic on an open set except at one point, and bounded there, extends holomorphically across that point

Let $\Omega \subseteq \mathbb{C}$ be open, let $z_0 \in \Omega$, and let $f$ be holomorphic on $\Omega \setminus \{z_0\}$. Suppose $f$ is bounded on $\Omega \setminus \{z_0\}$. Then there is a holomorphic function $F$ on $\Omega$ with $F = f$ on $\Omega \setminus \{z_0\}$; that is, $z_0$ is a removable singularity of $f$.

## Proof sketch

Take a closed disc $\overline{D}$ centred at $z_0$ inside $\Omega$, with boundary circle $C$. Fix $z \in D$ with $z \ne z_0$. Cauchy's theorem for a multiple keyhole contour, which omits small circles about $z$ and $z_0$, gives $f(z) = \frac{1}{2\pi i}\int_C \frac{f(\zeta)}{\zeta - z}\,d\zeta - \frac{1}{2\pi i}\int_{\gamma_\varepsilon} \frac{f(\zeta)}{\zeta - z}\,d\zeta$, where $\gamma_\varepsilon$ is the circle of radius $\varepsilon$ about $z_0$. Since $f$ is bounded, the second integral is $O(\varepsilon)$ and so vanishes as $\varepsilon \to 0$. The first integral is a Cauchy-type integral over a circle, so it defines a holomorphic function on $D$, which extends $f$.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)
- [Isolated singularity, removable singularity, pole and essential singularity](isolated-singularity-and-its-types.md)

## Proof depends on

- [Complex derivative at a point](../cauchy-riemann-equations/complex-derivative.md)
- [Factorization at a zero of a holomorphic function](../local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Expansion

A good expansion of this node links each result it uses: Holomorphic function; Topology induced by a metric; Cauchy integral formula on a disc; Cauchy's theorem for a multiple keyhole contour: if $f$ is holomorphic on an open set containing a closed disc with finitely many disjoint open subdiscs of its interior removed, then the integral of $f$ over the outer circle equals the sum of its integrals over the inner circles, all positively oriented; For a function $\varphi$ continuous on a circle $C$, the Cauchy-type integral $z \mapsto \int_C \varphi(\zeta)/(\zeta - z)\,d\zeta$ is holomorphic on the complement of $C$, in particular on the open disc bounded by $C$; Estimate for contour integrals: $\left|\int_\gamma f(z)\,dz\right| \le \sup_{z \in \gamma} |f(z)| \cdot \operatorname{length}(\gamma)$ for $f$ continuous on a piecewise-smooth curve $\gamma$ in $\mathbb{C}$.

- Define $g:\Omega\to\mathbb C$ by $g(z)=(z-z_0)^2f(z)$ for $z\ne z_0$ and $g(z_0)=0$ (Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).
- Prove that $g$ is [holomorphic](../cauchy-riemann-equations/holomorphic-function.md) on $\Omega\setminus\{z_0\}$, as a product of holomorphic functions there (stated without proof in Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).
- Prove that $g$ has [complex derivative](../cauchy-riemann-equations/complex-derivative.md) $0$ at $z_0$: for $z\ne z_0$ the difference quotient $\frac{g(z)-g(z_0)}{z-z_0}$ equals $(z-z_0)f(z)$, which tends to $0$ as $z\to z_0$ because $f$ is bounded near $z_0$ (Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).
- Prove that $g$ is holomorphic on $\Omega$ with $g(z_0)=0$ and $g'(z_0)=0$, so that the [factorization at a zero](../local-normal-form-of-holomorphic-functions/factorization-at-a-holomorphic-zero.md) applies to $g$ at $z_0$ (Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).
- Prove that if $g$ vanishes on some [open disc](../../../../Topology/metric-spaces/metric-open-ball.md) $D$ about $z_0$ in $\Omega$, then $f=g/(z-z_0)^2$ vanishes on $D\setminus\{z_0\}$, so setting $F=f$ on $\Omega\setminus\{z_0\}$ and $F(z_0)=0$ gives a function that is zero on $D$ and equals the holomorphic $f$ on the open set $\Omega\setminus\{z_0\}$, hence is holomorphic on $\Omega$.
- Prove that otherwise $g(z)=(z-z_0)^m h(z)$ on $\Omega$ with $h$ holomorphic, $h(z_0)\ne0$ and $m\ge2$, the order being at least $2$ because $g(z_0)=0$ and $g'(z_0)=0$ (stated without proof in Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).
- Prove that $F(z)=(z-z_0)^{m-2}h(z)$ is holomorphic on $\Omega$ and equals $g(z)/(z-z_0)^2=f(z)$ for $z\ne z_0$, so that $z_0$ is a [removable singularity](isolated-singularity-and-its-types.md) of $f$ (Lebl, 2026, §5.2, proof of Theorem 5.2.2, p. 125).

## Sources

- Elias M. Stein and Rami Shakarchi, Complex Analysis, Princeton Lectures in Analysis, vol. 2, Princeton University Press, 2003.
- Jiří Lebl, *Guide to Cultivating Complex Analysis: Working the Complex Field*, version 1.10 (November 5, 2026), §5.2, Theorem 5.2.2 (Riemann extension theorem) and its proof, p. 125, with Definition 5.2.1, p. 124, and Lemma 5.1.1, p. 122, <https://www.jirka.org/ca/ca.pdf>.
- Read in the author-hosted version 1.10 (SHA-256 e36ed0826abe88402553dcd96230899a6b6477988e29754878d10efbe818a1b1); step locators follow its printed page numbers.
