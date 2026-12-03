# The left-curtain coupling minimizes products of a decreasing and a convex cost

Let $\mu \preceq_C \nu$ be finite measures with finite first moment, let $\varphi : \mathbb R \to [0, \infty[$ be nonincreasing and $\psi : \mathbb R \to [0, \infty[$ strictly convex, and let $c(x, y) = \varphi(x) \psi(y)$. Then $\int c\,d\pi_{lc} \le \int c\,d\pi$ for every martingale transport plan $\pi$ from $\mu$ to $\nu$, where $\pi_{lc}$ is the [left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md). If $\varphi$ is strictly decreasing, $\pi_{lc}$ is the only martingale transport plan of finite cost with this property.

## Depends on

- [The left-curtain transport plan](../left-curtain-martingale-coupling/left-curtain-transport-plan.md)

## Proof depends on

- [The shadow of a measure](../left-curtain-martingale-coupling/the-shadow-of-a-measure.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)
- [Strassen's theorem on the line](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/strassen-theorem-on-the-line.md)
- [Jensen's inequality](../../../integration/jensen-s-inequality-for-integrals/jensen-s-inequality/jensen-inequality.md)

## Proof

For a martingale plan $\rho$ write $\nu^\rho_u$ for the second marginal of $\rho$ restricted to $]-\infty, u] \times \mathbb R$, and $\varphi^{-1}(t) = \sup\{x : \varphi(x) \ge t\}$. Since $\varphi$ is nonincreasing, $\{x : \varphi(x) \ge t\}$ is the half-line up to $\varphi^{-1}(t)$, closed or open; and $\varphi(x) = \int_0^\infty 1_{\{\varphi(x) \ge t\}}\,dt$. By Tonelli's theorem, for every martingale plan $\rho$,

$$\int c\,d\rho = \int_0^\infty \int \psi\,d\nu^\rho_{\{\varphi \ge t\}}\,dt, \tag{16}$$

where $\nu^\rho_{\{\varphi \ge t\}}$ is the second marginal of $\rho$ on $\{\varphi \ge t\} \times \mathbb R$. For any martingale plan $\rho$ and half-line $H$, the second marginal of $\rho$ on $H \times \mathbb R$ lies below $\nu$ and is above $\mu|_H$ in the convex order, by Jensen's inequality for the conditional laws. For a closed half-line $H = ]-\infty, a]$ the marginal of $\pi_{lc}$ is the shadow of $\mu|_H$, so its minimality gives $\nu^{\pi_{lc}}_H \preceq_C \nu^\pi_H$. For an open half-line $H = ]-\infty, a[$, take $u_n \uparrow a$: the closed case gives $\nu^{\pi_{lc}}_{u_n} \preceq_C \nu^\pi_{u_n}$; both sequences increase to the marginals on $H$, staying below $\nu$, so for convex $\phi$ with $|\phi(y)| \le a'|y| + b'$ dominated convergence passes the inequality $\int \phi\,d\nu^{\pi_{lc}}_{u_n} \le \int \phi\,d\nu^\pi_{u_n}$ to the limit, and part 2 of the [elementary relations](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md) gives $\nu^{\pi_{lc}}_H \preceq_C \nu^\pi_H$. In both cases $\int \psi\,d\nu^{\pi_{lc}}_H \le \int \psi\,d\nu^\pi_H$; integrating in $t$ gives $\int c\,d\pi_{lc} \le \int c\,d\pi$.

For uniqueness, let $\pi$ have finite cost equal to that of $\pi_{lc}$, so equality holds in the inner integrals for almost every $t$. If $\eta \preceq_C \eta'$ and $\int \psi\,d\eta = \int \psi\,d\eta' < \infty$, Strassen's theorem gives a martingale plan from $\eta$ to $\eta'$, and the equality case of Jensen's inequality for the strictly convex $\psi$ forces almost every conditional law to be a Dirac mass, so $\eta = \eta'$. Hence the two marginals agree for almost every $t$. When $\varphi$ is strictly decreasing, the right endpoint $a(t)$ of $\{\varphi \ge t\}$ is a continuous nonincreasing function of $t \in\, ]\inf \varphi, \sup \varphi[$ (a jump of $a$ would make $\varphi$ constant on an interval) tending to $\mp\infty$ at the ends, so the endpoints $a(t)$ for $t$ outside a null set are dense in $\mathbb R$. For a half-line $H$ with right endpoint $a > u$, the marginal on $H \times \mathbb R$ exceeds $\nu^\rho_u$ by a measure of mass at most $\mu(]u, a])$, which tends to $0$ as $a \downarrow u$. So $\nu^\pi_u = \nu^{\pi_{lc}}_u$ for every $u$, and $\pi = \pi_{lc}$ by the characterization of the left-curtain plan.

Uniqueness is stated here for strictly decreasing $\varphi$; for constant $\varphi$ all martingale transport plans have the same cost.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 6, Theorem 6.3 and its proof, with the layer-cake formula (16).
