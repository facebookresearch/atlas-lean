# Observed-data density under copula-dependent censoring

Let $T$ and $C$ be a survival and a censoring time, real random variables whose joint law on $\mathbb R^2$ has margins with measurable and nonnegative densities $f_T, f_C$ with respect to Lebesgue measure; let $F_T, F_C$ be their distribution functions, and observe $Y = \min(T, C)$ and $\Delta = \mathbf 1\{T \le C\}$. Then $F_T$ and $F_C$ are continuous and, by Sklar's theorem, there is a copula $\mathcal C$ with $F_{T,C}(t, c) = \mathcal C(F_T(t), F_C(c))$ for all real $t, c$, unique on $[0, 1]^2$. Continuous margins alone do not exclude ties: if $T = C$ is uniform on $[0, 1]$, both margins have densities but $\Delta = 1$ always, and the copula $\min(u, v)$ is not differentiable on the diagonal. Assume therefore that $(T, C)$ has a joint density, and that $\mathcal C$ is differentiable in each variable at every point of $(0, 1)^2$, with partial derivatives

$$h_{C|T}(v \mid u) = \frac{\partial}{\partial u}\mathcal C(u, v), \qquad h_{T|C}(u \mid v) = \frac{\partial}{\partial v}\mathcal C(u, v)$$

continuous on $(0, 1)^2$; where a partial derivative does not exist, it is read as $0$. Then $P(T = C) = 0$; for every $c$, the conditional distribution function of $C$ given $T = t$ satisfies $F_{C|T}(c \mid t) = h_{C|T}(F_C(c) \mid F_T(t))$ for almost every $t$ under the law of $T$. Let $F_Y$ be the distribution function of $Y$; then

$$F_Y(y) = F_T(y) + F_C(y) - \mathcal C(F_T(y), F_C(y)) \qquad \text{for every } y;$$

and the sub-distributions $B \mapsto P(Y \in B, \Delta = 1)$ and $B \mapsto P(Y \in B, \Delta = 0)$ of $Y$ have, with respect to Lebesgue measure, the densities

$$f_{Y,\Delta}(y, 1) = \bigl\{1 - h_{C|T}(F_C(y) \mid F_T(y))\bigr\} f_T(y), \qquad f_{Y,\Delta}(y, 0) = \bigl\{1 - h_{T|C}(F_T(y) \mid F_C(y))\bigr\} f_C(y),$$

which are nonnegative for almost every $y$: the two density identities hold Lebesgue-almost everywhere.

For the Archimedean construction, let $\psi : \mathbb R \to \mathbb R$ be continuous and strictly decreasing on $(0, 1]$ with $\psi(1) = 0$, let $\psi(0+) = \lim_{t \to 0^+} \psi(t)$, finite or $+\infty$, and let $\mathcal C_\psi(u, v) = \psi^{[-1]}(\psi(u) + \psi(v))$ for $u, v > 0$, with the pseudo-inverse $\psi^{[-1]}(s) = \sup\{t \in (0, 1] : s \le \psi(t)\}$, with value $0$ if this set is empty. Set $\mathcal C_\psi(u,v)=0$ if $u\le0$ or $v\le0$; no convexity of $\psi$ is assumed, so $\mathcal C_\psi$ need not be a copula. At $u, v \in (0, 1]$ with $\psi(u) + \psi(v) < \psi(0+)$, one has $\mathcal C_\psi(u, v) \in (0, 1]$ and $\psi(\mathcal C_\psi(u, v)) = \psi(u) + \psi(v)$. Take derivatives within $[0, 1]$: one-sided at $1$, ordinary at points of $(0, 1)$. If $\psi$ is differentiable at $u$ and at $\mathcal C_\psi(u, v)$ with $\psi'(\mathcal C_\psi(u, v)) \ne 0$, then $\partial_u\mathcal C_\psi(u,v) = \psi'(u)/\psi'(\mathcal C_\psi(u, v))$; symmetrically, if $\psi$ is differentiable at $v$ and at $\mathcal C_\psi(u, v)$ with $\psi'(\mathcal C_\psi(u, v)) \ne 0$, then $\partial_v\mathcal C_\psi(u,v) = \psi'(v)/\psi'(\mathcal C_\psi(u, v))$. Under independence ($\mathcal C(u,v) = uv$) the densities reduce to the classical $f_T(y)\{1 - F_C(y)\}$ and $f_C(y)\{1 - F_T(y)\}$.

## Sources

- C. Czado and I. Van Keilegom, "Dependent censoring based on parametric copulas", *Biometrika* 110 (2023), 721–738, <https://doi.org/10.1093/biomet/asac067>. Locators in the open preprint arXiv:2104.06872v1, titled "Dependent censoring based on copulas": §2, Eqs. (2.1)–(2.4) and the Appendix derivation; §3, Eq. (3.1) and the ensuing interior derivative formulas. The tie example, the absence of ties under a joint density, the reduction under independence, the real-time and endpoint generalizations and the exact hypotheses above are supplied by the linked result.
