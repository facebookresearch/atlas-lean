# Conformal-radius deficit for two disjoint plane domains

Let $U,V\subset\mathbb C$ be disjoint simply connected domains with $a\in U$, $b\in V$. For a domain $U$ marked at $a$, write $r_U(a)=|f'(0)|$ for the conformal radius, where $f$ maps the unit disc biholomorphically onto $U$ with $f(0)=a$. Then

$$
 r_U(a)\,r_V(b)\le |a-b|^2.
$$

Equality holds exactly when $U,V$ are the complementary open half-planes bounded by the perpendicular bisector of $[a,b]$, containing their respective marked points. No boundary regularity of either domain is assumed.

Here is an exact deficit identity. Let $M(z)=(z-a)/(z-b)$ on the Riemann sphere, $D=M(U)$, $E=M(V)$ (so $\infty\in E$), and $K=\widehat{\mathbb C}\setminus E$. Let $F$ be a conformal map from the unit disc onto $D$ taking $0$ to $0$, and $G$ one from the exterior unit disc, including infinity, onto $E$ taking infinity to infinity. Write their expansions as

$$
 F(z)=\sum_{j\ge1}a_jz^j,\qquad G(z)=c z+c_0+\sum_{j\ge1}b_jz^{-j}.
$$

Then $r=|a_1|=r_U(a)/|a-b|$, $C=|c|=|a-b|/r_V(b)$, and, for ordinary planar area,

$$
 C^2-r^2=\sum_{j\ge2}j|a_j|^2+\sum_{j\ge1}j|b_j|^2+\frac{\operatorname{area}(K\setminus D)}{\pi}.
$$

The leftover area includes any parts of the two boundaries that belong to neither image.

## Depends on

- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): conformal maps here are holomorphic bijections with holomorphic inverse, using the coordinate $1/z$ at infinity. Rotating the source parameter makes the derivative of any marked disc map positive real; the uniqueness of the normalized Riemann map then gives the same derivative modulus for all such maps.
- [Open unit disc](unit-disk.md): write $\mathbb D=\{|z|<1\}$. Inversion $z\mapsto 1/z$ identifies the exterior with $\mathbb D$ on the sphere, interchanging $\infty$ and $0$. Since $E$ contains a neighborhood of infinity, $K$ is a compact plane set; disjointness gives $D\subseteq K$.

## Proof depends on

- [Riemann mapping theorem](riemann-mapping-normalized.md): choose normalized disc maps $f,g$ onto the original marked domains (inverses of the normalized Riemann maps). Take $F=M\circ f$ and $G(z)=M(g(1/z))$. Because $M^\prime(a)=1/(a-b)$, $|F^\prime(0)|=r_U(a)/|a-b|$. Since $M(w)=1+(b-a)/(w-b)$ and $g(1/z)=b+g^\prime(0)/z+O(z^{-2})$, the pole of $G$ at infinity is simple with leading coefficient $(b-a)/g^\prime(0)$. Rotating the disc parameters changes neither of the claimed moduli nor the sums of squared coefficient moduli.
- [Laurent expansion on an annulus](../../cauchy-theory/laurent-expansion.md): the Taylor series of $F$ and the Laurent series of $G$ converge with their first derivatives uniformly on circles of radii $h<1$ and $R>1$, respectively (apply the power series theorem strictly inside the convergence disc, using $1/z$ for the negative powers). For $0<h<1$ the curve $F(he^{it})$, $0\le t\le2\pi$, is a regular analytic simple loop bounding $D_h=F(\{|z|<h\})$. For $R>1$ the loop $G(Re^{it})$ bounds $K_R=\widehat{\mathbb C}\setminus G(\{|z|>R\}\cup\{\infty\})$. To see which edge it bounds, $G$ maps the closed exterior of radius $R$ homeomorphically onto its compact spherical image and has a holomorphic inverse near the loop. The side $|z|>R$ maps to the unbounded side. On both parametrizations the bounded part lies locally to the left, since a conformal map preserves orientation. All these loops have area zero, as smooth compact curves.
- [Green's theorem](../../../real-functions/multivariable-calculus/greens-theorem.md): for a counterclockwise loop $w=X+iY$ just constructed, Green’s formula for $(-Y/2,X/2)$ gives enclosed area $\tfrac12\int (X\,dY-Y\,dX)=\tfrac12\operatorname{Im}\int_0^{2\pi}\overline{w(t)}w^\prime(t)dt$. For a trigonometric polynomial $w(t)=\sum_k d_k e^{ikt}$ orthogonality makes this expression $\pi\sum_k k|d_k|^2$: each diagonal frequency contributes its signed index. Uniform convergence of the series and their derivatives on the chosen circles permits passage from finite truncations to the integral. In particular the interior area is $\pi\sum_{j\ge1}j|a_j|^2h^{2j}$, and the compact exterior complement has area $\pi(C^2R^2-\sum_{j\ge1}j|b_j|^2R^{-2j})$. This proves the signed area formulas without appealing to any boundary extension of $F$ or $G$ at the unit circle.
- [Continuity from below for increasing families of sets](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): as $h\uparrow1$ the $D_h$ increase to $D$; as $R\downarrow1$ the compact $K_R$ decrease to $K$, all eventually contained in the bounded set $K_2$. Area therefore converges on both exhaustions (on the second, take increasing complements relative to $K_2$). Monotone convergence of the nonnegative coefficient sums gives $\operatorname{area}(D)/\pi=\sum_{j\ge1}j|a_j|^2$ and $\operatorname{area}(K)/\pi=C^2-\sum_{j\ge1}j|b_j|^2$. Finiteness follows in the interior from $D\subseteq K$ and in the exterior from the nonnegative areas of $K_R$, so subtraction introduces no infinite difference. Subtract the two area identities and isolate $|a_1|^2$ to obtain the stated deficit. Nonnegativity gives $r\le C$, exactly the product bound.
- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): the signed coefficient computation on each analytic circle above is also the polarized Parseval identity for the pair consisting of the curve and its angular derivative. In the final deficit all contributions are nonnegative. They vanish separately in equality: $F(z)=a_1z$ and $G(z)=cz+c_0$. Thus $D$ is the open disc of radius $r$ centered at zero and $K$ the closed disc of radius $C$ centered at $c_0$. Inclusion gives $r+|c_0|\le C$ (take the supremum of $|w-c_0|$ over $w\in D$). Equality of the radii forces $c_0=0$. Since the original domains lie in the plane, neither contains infinity; its image $M(\infty)=1$ belongs to neither $D$ nor $E$. With these concentric complementary discs this forces $r=C=1$. The inverse images are therefore exactly $|z-a|<|z-b|$ and $|z-a|>|z-b|$. Conversely for these half-planes $M$ maps them onto the unit disc and its spherical exterior. The identity map and the exterior identity give $r=C=1$, so the product bound is attained.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=412), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix A.1.1, (A.1.4), printed p. 402, for the counterclockwise planar Green formula. The signed coefficient areas on the two exhaustions, the deficit formula and the equality characterization for the marked domains are deductions here.
