# Product identity for the transform of an affine process on the closed half-space

Let $X$ be an [affine process](affine-process-kst.md), let $t \ge 0$, and for $u \in \mathcal U$ and $y \in D$ put $g(u, y) = \mathbb E^y[f_u(X_t)]$. Then

$$
g(u, x)\,g(u, \xi) = g(u, x + \xi)\,g(u, 0) \qquad\text{for all } x, \xi \in D \text{ and } u \in \mathcal U.
$$

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../../../../Analysis/complex-analysis/cauchy-theory/maximum-modulus-principle.md)
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../../Topology/metric-spaces/heine-borel.md)
- [Dominated convergence theorem for nonnegative functions](../../../../../MeasureTheory/integration/dominated-convergence-theorem/tendsto-lintegral-of-dominated-convergence.md)
- [Additivity and positive homogeneity of the integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-nonnegative-additive-homogeneous.md)

Write $\mu_y$ for the law of $X_t$ under $\mathbb P^y$, a probability measure on $D$, so $g(u, y) = \int_Df_u\,d\mu_y$, and $h(u) = g(u, x)g(u, \xi) - g(u, x + \xi)g(u, 0)$.

*Bound and continuity.* For $u \in \mathcal U$ and $y \in D$, $|f_u(y)| = e^{\langle\mathrm{Re}\,u_I, y_I\rangle} \le 1$ because $y_I \ge 0$, $\mathrm{Re}\,u_I \le 0$ and $\mathrm{Re}\,u_J = 0$; hence $|g| \le 1$ on
$\mathcal U \times D$ and $|h| \le 2$ on $\mathcal U$. If $u_n \to u$ in $\mathcal U$, then $f_{u_n} \to f_u$ pointwise on $D$; the nonnegative functions $1 \pm \mathrm{Re}\,f_{u_n}$ and $1 \pm \mathrm{Im}\,f_{u_n}$ are
bounded by $2$, so dominated convergence for nonnegative functions with additivity of the integral gives $g(u_n, y) \to g(u, y)$. So $g(\cdot, y)$ and $h$ are continuous on $\mathcal U$.

*The imaginary set.* For $u \in i\mathbb{R}^d$, the definition gives $g(u, y) = \Phi(t, u)e^{\langle y, \psi(t, u)\rangle}$, and both sides of the identity equal $\Phi(t, u)^2e^{\langle x + \xi, \psi(t, u)\rangle}$; so $h = 0$ on $i\mathbb{R}^d$.

*Induction over the coordinates of $I$.* For $0 \le k \le m$ let

$$
\mathcal U_k = \{u \in \mathcal U : \mathrm{Re}\,u_j = 0 \text{ for } k < j \le m\},
$$

so $\mathcal U_0 = i\mathbb{R}^d$ and $\mathcal U_m = \mathcal U$. Suppose $h = 0$ on
$\mathcal U_{k-1}$, fix $u \in \mathcal U_k$, and for $z \in \overline{\mathbb C_-} = \{z : \mathrm{Re}\,z \le 0\}$ let $u(z)$ be $u$ with its $k$-th coordinate replaced by $z$, so $u(z) \in \mathcal U_k$, and $u(z) \in \mathcal U_{k-1}$ when
$\mathrm{Re}\,z = 0$. Put $\varphi(z) = h(u(z))$. Then (a) $\varphi = 0$ on $i\mathbb{R}$; (b) $\varphi$ is continuous on $\overline{\mathbb C_-}$ and $|\varphi| \le 2$ there; and (c) $\varphi$ is complex differentiable on
the open half-plane $\mathbb C_- = \{\mathrm{Re}\,z < 0\}$. For (c), fix $z_0 \in \mathbb C_-$ and $\varepsilon = -\mathrm{Re}\,z_0/2$; for each $y \in D$, $G(z, \eta) = f_{u(z)}(\eta)$ has the complex derivative
$G'(z, \eta) = \eta_kG(z, \eta)$ in $z$, and on the neighbourhood $\{\mathrm{Re}\,z < -\varepsilon\}$ of $z_0$, $|G'(z, \eta)| \le \eta_ke^{-\varepsilon\eta_k} \le 1/(e\varepsilon)$ since $\eta_k \ge 0$ and the other factors have modulus at
most $1$. The constant $1/(e\varepsilon)$ is integrable for the probability $\mu_y$ and $G(z_0, \cdot)$ is bounded and continuous, so differentiation under a dominated derivative,
with $\mathbb K = \mathbb C$ and $H = \mathbb C$, makes $z \mapsto g(u(z), y)$ complex differentiable at $z_0$; $\varphi$ is a sum of products of four such functions.

*Maximum modulus on half-discs.* Let $R > 1$, $W_R = \{z : \mathrm{Re}\,z < 0, |z| < R\}$ and $K_R = \{z : \mathrm{Re}\,z \le 0, |z| \le R\}$, and $F(z) = \varphi(z)/(z - 1)$ for $\mathrm{Re}\,z \le 0$ and $F(z) = 0$ otherwise, which is continuous on $K_R$
and complex differentiable on the open set $W_R$, where $z - 1 \ne 0$. $W_R$ is open and convex, hence preconnected; $K_R$ is closed and bounded, hence compact, and it is the closure of
$W_R$, whose frontier is contained in the segment $\{iy : |y| \le R\}$ together with the arc $\{z : |z| = R, \mathrm{Re}\,z \le 0\}$. By the extreme value theorem $|F|$ attains its maximum on $K_R$ at
some $z^*$. If $z^* \in W_R$, the maximum modulus principle makes $F$ constant on $W_R$, hence on its closure $K_R$, so the maximum is also attained on the frontier; in either case
$\max_{K_R}|F|$ is attained on the segment, where $F = 0$ by (a), or on the arc, where $|F| \le 2/(R - 1)$ by (b) and $|z - 1| \ge |z| - 1$. Hence $|\varphi(z)| \le 2|z - 1|/(R - 1)$ for every $z \in K_R$, and
letting $R \to \infty$ gives $\varphi(z) = 0$ for every $z \in \overline{\mathbb C_-}$. In particular $h(u) = \varphi(u_k) = 0$; so $h = 0$ on $\mathcal U_k$, and by induction on $\mathcal U$. The source obtains this
step from analyticity in $u_I$ on $\mathcal U^\circ$ and the Schwarz reflection principle; the argument above uses only the bound $|h| \le 2$ and one coordinate at a time.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, proof of Lemma 2.5 (the extension of the product identity from $i\mathbb{R}^d$ to $\mathcal U$). Read in the publisher's free-to-read published version.
