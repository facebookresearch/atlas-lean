# Random techniques and supply chains

There is a unit mass of entrepreneurs $j \in [0, 1]$, each the sole producer of a differentiated good. A representative household supplies $L$ units of labor inelastically and consumes the bundle $C = \bigl(\int_0^1 c_j^{(\varepsilon - 1)/\varepsilon}\, dj\bigr)^{\varepsilon/(\varepsilon - 1)}$.

To produce, an entrepreneur must adopt a *technique*. A technique $\varphi$ has a buyer $b(\varphi)$, a supplier $s(\varphi)$ and a match-specific productivity $z(\varphi)$, and lets the buyer produce

$$y = \frac{1}{\alpha^\alpha (1 - \alpha)^{1 - \alpha}}\, z(\varphi)\, x^\alpha\, l^{1 - \alpha}$$

units of her good from $x$ units of the supplier's good and $l$ units of labor, with $0 \le \alpha < 1$ (a range this page makes explicit: Section 1 of the source leaves it implicit, and treats $\alpha = 0$ as a special case). The set $\Phi$ of all techniques is random: the number of techniques with which an entrepreneur can produce is Poisson with mean $M$; the supplier of each is drawn uniformly from all entrepreneurs; and the productivities are drawn from a distribution $H$ whose support is bounded below by some $z_0 > 0$ and which satisfies $\lim_{z \to \infty} z^\beta (1 - H(z)) = 0$ for some $\beta > \varepsilon - 1$.

A *supply chain* for entrepreneur $j$ is an infinite sequence of techniques $(\varphi_k)_{k \ge 0}$ with $b(\varphi_0) = j$ and $s(\varphi_k) = b(\varphi_{k+1})$ for every $k$; it may cycle. An entrepreneur can produce only if she has at least one supply chain.

Each realization of $\Phi$ is a weighted directed graph whose nodes are the entrepreneurs and whose edges are the techniques. The source's Section 2 adds the market structure, bilateral contracts stable against deviations by countable coalitions, that determines which edges are used; this page states only the environment.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 1 (the environment: preferences, techniques and the production function (1), the random set of techniques, Assumption 1, supply chains) and Section 2 (market structure and countable stability).
