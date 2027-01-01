# Computer-assisted contraction and sign change for the periodic FitzHugh-Nagumo pulse

Fix $\epsilon = 1/100$, $\gamma = 5$, $a = 1/10$, $\ell = 128$, $\rho = \log(1 + 2^{-10})$, and $\delta = 2^{-60}$. In the space $\mathcal{F}_0$ and operator $\mathcal{N}_c$ of the [fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md), define the inner product $Q(g, h) = \sum_{k=-\infty}^\infty g_k h_k$ on Fourier coefficients, write $B_s(q) = \{g \in \mathcal{F}_0 : \lVert g - q \rVert < s\}$, and equip [bounded linear operators](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md) on $\mathcal{F}_0$ with the operator norm $\lVert \cdot \rVert$. Given Fourier polynomials $p_0, p_1 \in \mathcal{F}_0$ with $Q(p_1, p_1) = 1$ and a bounded linear operator $A$ on $\mathcal{F}_0$, define $\mathbb{P}g = g - Q(g, p_1)p_1$, $\mathcal{N}'_c(g) = \mathbb{P}\mathcal{N}_c(g)$, and the quasi-Newton map

$$\mathcal{M}_c(h) = h + \mathcal{N}'_c(p_0 + Ah) - (p_0 + Ah), \qquad h \in \mathcal{F}_0.$$

There exist two Fourier polynomials $p_0, p_1 \in \mathcal{F}_0$ with $Q(p_1, p_1) = 1$, an open interval $J$, and constants $c_0 = 0.4703363082\ldots$ and $R > 0$ such that: for every $g \in B_R(p_0)$ there exists a unique $\bar g \in J$ for which $\varphi = g + \bar g$ satisfies $\langle \gamma f(\varphi) - \varphi \rangle = 0$; the map $(c, g) \mapsto \mathcal{N}_c(g)$ is [Fréchet differentiable](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md) on an open neighborhood of $I \times B_R(p_0)$ where $I = [c_0 - \delta, c_0 + \delta]$; there exist a bounded linear operator $A$ on $\mathcal{F}_0$ and positive constants $K, r, \varepsilon$ satisfying $\varepsilon + Kr < r$ and $\lVert A \rVert r \le R$ such that $c \mapsto Q(\mathcal{N}_c(g), p_1)$ changes sign on $I$ for every $g \in B_r(p_0)$ and, for every $c \in I$, $\mathcal{M}_c$ satisfies

$$\lVert \mathcal{M}_c(0) \rVert < \varepsilon, \qquad \lVert D\mathcal{M}_c(h) \rVert < K, \qquad h \in B_r(0).$$

## Depends on

- [Fixed-point reduction for periodic FitzHugh-Nagumo travelling pulses](periodic-pulse-fixed-point-reduction-fitzhugh-nagumo.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Fréchet derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Open ball in the norm metric](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Fréchet differentiability at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/differentiability-at-a-point.md)

## Proof depends on

- [Intermediate value theorem on a closed interval](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)
- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [Fréchet derivative of a bounded bilinear map](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-bounded-bilinear-map/linear-approximation-of-a-bounded-bilinear-map.md)
- [Fréchet derivative of a pair of maps](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/product-valued-derivatives/derivatives-of-maps-into-products/pairing-two-derivatives.md)
- [Linear part of a continuous affine map as its derivative](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-linear-and-affine-maps/the-linear-part-is-the-derivative.md)
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Fréchet derivative of a sum](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)

## Expansion

- **Mean equation and regularity.** A choice of Fourier polynomials $p_0, p_1 \in \mathcal{F}_0$ with $Q(p_1, p_1) = 1$, an open interval $J$, and constants $c_0 = 0.4703363082\ldots$, $R > 0$ such that every $g \in B_R(p_0)$ determines a unique $\bar g \in J$ satisfying $\langle \gamma f(g + \bar g) - (g + \bar g) \rangle = 0$ and $(c, g) \mapsto \mathcal{N}_c(g)$ is Fréchet differentiable on an open neighborhood of $I \times B_R(p_0)$ (Arioli and Koch 2015, Section 5.1).
- **Sign change.** A change of sign of $c \mapsto Q(\mathcal{N}_c(g), p_1)$ on $I = [c_0 - 2^{-60}, c_0 + 2^{-60}]$ for every $g \in B_r(p_0)$, with the same $r$ as in the bounds below (Arioli and Koch 2015, Section 5.1).
- **Quasi-Newton bounds.** A bounded linear operator $A$ on $\mathcal{F}_0$ and positive constants $K, r, \varepsilon$ with $\varepsilon + Kr < r$ and $\lVert A \rVert r \le R$ such that $\lVert \mathcal{M}_c(0) \rVert < \varepsilon$ and $\lVert D\mathcal{M}_c(h) \rVert < K$ for every $c \in I$ and $h \in B_r(0)$ (Arioli and Koch 2015, Section 5.1, Equation (5.1)).

## Sources

- G. Arioli and H. Koch, *Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation*, Nonlinear Anal. 113 (2015), 51–70, Section 2.1, Eqs. (2.11)–(2.14) and Lemma 2.1, Section 5.1, and Ref. [37] (`mp_arc 13-91`, `ftp://ftp.ma.utexas.edu/pub/papers/koch/fhn/index.html`), <https://doi.org/10.1016/j.na.2014.09.023>.
- Source misprint note: Eq. (2.12) and Lemma 2.1 on p. 6 print $Q(\mathcal{N}'_c(g), p_1)$ where $Q(\mathcal{N}_c(g), p_1)$ is required, because $\mathcal{N}'_c = \mathbb{P}\mathcal{N}_c$ with $\mathbb{P}g = g - Q(g, p_1)p_1$ and $Q(p_1, p_1) = 1$ satisfies $Q(\mathcal{N}'_c(g), p_1) \equiv 0$, whereas $\mathcal{N}_c(g_c) - g_c = Q(\mathcal{N}_c(g_c), p_1)p_1$ at any fixed point $g_c$ of $\mathcal{N}'_c$.
