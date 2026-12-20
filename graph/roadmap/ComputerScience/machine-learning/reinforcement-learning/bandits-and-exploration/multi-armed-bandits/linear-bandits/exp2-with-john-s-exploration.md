# Exp2 with John's exploration

Let $d \ge 1$ and let $\mathcal K \subset \mathbb R^d$ be a set of $N$ points such that the closed Euclidean unit
ball $\mathbb B$ has the least volume among all
[ellipsoids](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md) that contain the convex
hull of $\mathcal K$. Let $u_1, \dots, u_M$ and $\mu_1, \dots, \mu_M$ be contact points and weights provided by
[John's theorem for the minimal-volume enclosing ellipsoid](../../../../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-for-the-minimal-volume-enclosing-ellipsoid.md)
for that convex hull, which is a convex body, so that $\sum_{i} \mu_i u_i u_i^{\top} = I_d / d$. The $u_i$ lie in
$\mathcal K$; the distribution on $\mathcal K$ that puts mass $\mu_i$ on
$u_i$ is called John's exploration distribution. For $\eta > 0$ and $0 < \gamma \le 1$, Exp2 with John's exploration is the
following randomized forecaster for loss vectors $\ell_1, \ell_2, \dots \in \mathbb R^d$, which sees only the loss
$\langle X_t, \ell_t \rangle$ of the point $X_t$ it plays. In round $t = 1, 2, \dots$ it draws $X_t$ from

$$
p_t(x) = (1 - \gamma)\,
\frac{\exp\big(-\eta \sum_{s < t} \langle x, \tilde \ell_s \rangle\big)}{\sum_{y \in \mathcal K} \exp\big(-\eta \sum_{s < t} \langle y, \tilde \ell_s \rangle\big)}
+ \gamma \sum_{i=1}^{M} \mu_i\, \mathbb 1[x = u_i],
\qquad x \in \mathcal K ,
$$

observes $\langle X_t, \ell_t \rangle$, and forms the estimate

$$
\tilde \ell_t = \langle X_t, \ell_t \rangle\, P_t^{-1} X_t,
\qquad
P_t = \sum_{x \in \mathcal K} p_t(x)\, x x^{\top},
$$

where $\exp$ is the
[exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)
and $P_t$ is invertible.

## Depends on

- [Ellipsoid with centre $a$ and matrix $A$](../../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md)
- [John's theorem for the minimal-volume enclosing ellipsoid](../../../../../../Geometry/convex-geometry/convex-bodies/extremal-volume-and-area-bounds/john-dvoretzky-and-santalo/john-theorem-for-the-minimal-volume-enclosing-ellipsoid.md)
- [Power series of the exponential function](../../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

None.

## Sources

- S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), 1–122, doi:10.1561/2200000024; the version read is arXiv:1204.5721v2, whose page numbers are those of the journal version, Section 5.1, the loss estimate, with the invertibility of $P_t$, and the distribution (5.1), p. 67, with John's exploration distribution from Theorem 5.1, p. 66. The source assumes that $\mathcal K$ spans $\mathbb R^d$ and rewrites it, by a change of coordinates it refers to Bubeck, Cesa-Bianchi and Kakade (2012) for, so that the minimal-volume ellipsoid enclosing its convex hull is the unit ball of some inner product; the definition takes $\mathcal K$ in that position, with the Euclidean inner product. It also takes $\gamma \le 1$, where the source takes $\eta, \gamma > 0$.
- S. Bubeck, N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online Linear Optimization with Bandit Feedback*, Proceedings of the 25th Annual Conference on Learning Theory (COLT 2012), JMLR Workshop and Conference Proceedings 23 (2012); the version read is arXiv:1202.3079v1, Section 3, the preprocessing steps, whose step 4 notes that the contact points lie in the set of actions, and the estimate (1).
