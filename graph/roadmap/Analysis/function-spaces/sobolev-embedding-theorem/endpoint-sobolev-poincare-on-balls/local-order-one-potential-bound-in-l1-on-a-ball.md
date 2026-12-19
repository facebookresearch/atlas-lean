# Local order-one potential bound in L¹ on a ball

**Lemma (Kinnunen, Lemma 5.15 at $p=1$, p. 128, specialized to a ball).** Let $n\ge2$, let $B=B(x,r)$ be an open ball in $\mathbb R^n$ with $r>0$, and let $f\in L^1(B)$ with respect to Lebesgue measure. For $z\in B$ define

$$
P_Bf(z)=\int_B\frac{|f(y)|}{|z-y|^{n-1}}\,dy,
$$

where $|z-y|$ is the Euclidean distance and the integrand can be set to zero on the diagonal. Writing $|B|$ for the volume of $B$, there is a constant $C(n)$ depending only on $n$ such that

$$
\|P_Bf\|_{L^1(B)}\le C(n)|B|^{1/n}\|f\|_{L^1(B)}.
$$

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof

Fix $y\in B$. For $z\in B$, the triangle inequality gives $|z-y|\le |z-x|+|x-y|<2r$, so $B\subseteq B(y,2r)$. Let $\omega_{n-1}$ denote the surface measure of the unit sphere in $\mathbb R^n$. Polar integration about $y$ gives

$$
\int_B |z-y|^{1-n}\,dz
\le \int_{B(y,2r)} |z-y|^{1-n}\,dz
=\omega_{n-1}\int_0^{2r}\rho^{1-n}\rho^{n-1}\,d\rho
=2\omega_{n-1}r.
$$

Since $|B|=(\omega_{n-1}/n)r^n$, this last quantity equals $C(n)|B|^{1/n}$ with $C(n)=2\omega_{n-1}(n/\omega_{n-1})^{1/n}$. Since the integrand defining the potential is nonnegative, Tonelli's theorem gives

$$
\int_B P_Bf(z)\,dz
=\int_B |f(y)|\left(\int_B\frac{1}{|z-y|^{n-1}}\,dz\right)dy
\le C(n)|B|^{1/n}\int_B|f(y)|\,dy.
$$

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), Chapter 5, [Lemma 5.14, pp. 127–128](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=130) and [Lemma 5.15 at $p=1$, p. 128](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=131).
