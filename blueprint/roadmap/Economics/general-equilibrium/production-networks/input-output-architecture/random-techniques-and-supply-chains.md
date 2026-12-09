# Random techniques and supply chains

The class of environments is defined by the following conditions on supplied environment data and parameters on a probability space $(\Omega,P)$.

There is a unit mass of entrepreneurs `$j \in [0, 1]$`, each the sole producer of a differentiated good. Entrepreneurs and their goods use the same index, and the entrepreneur measure is Lebesgue measure restricted to $[0,1]$. A representative household supplies a fixed `$L \ge 0$` units of labor inelastically and, with $\varepsilon > 1$, consumes the bundle

$$C = \bigl(\int_0^1 c_j^{(\varepsilon - 1)/\varepsilon}\, dj\bigr)^{\varepsilon/(\varepsilon - 1)}.$$

Here $c:\mathbb R\to\mathbb R$ is nonnegative on $[0,1]$, and the inner CES integrand is Lebesgue integrable on that interval.

To produce, an entrepreneur must adopt a _technique_. A technique `$\varphi$` has a buyer `$b(\varphi)$`, a supplier `$s(\varphi)$` and a match-specific productivity `$z(\varphi)$`, and lets the buyer produce

$$y = \frac{1}{\alpha^\alpha (1 - \alpha)^{1 - \alpha}}\, z(\varphi)\, x^\alpha\, l^{1 - \alpha}$$

units of her good from nonnegative `$x$` units of the supplier's good and nonnegative `$l$` units of labor, with `$0 \le \alpha < 1$`. Powers are real powers using the convention $0^0=1$, including at $\alpha=0$. The set `$\Phi$` of all techniques is random: the number of techniques with which each entrepreneur can produce is Poisson with mean `$M \ge 0$`; for every entrepreneur and every potential slot $n\in\mathbb N$, the supplier is drawn unconditionally and uniformly from all entrepreneurs, and productivity is drawn unconditionally from a probability distribution `$H$` whose support is bounded below by some `$z_0 > 0$` and which satisfies `$\lim_{z \to \infty} z^\beta (1 - H(z)) = 0$` for some `$\beta > \varepsilon - 1$`. Here $H(z)$ denotes the cumulative distribution function of the productivity measure. All counts and all supplier and productivity slot draws are mutually independent across entrepreneurs and slots, including independence between the three kinds of draws. Each coordinate is almost-everywhere measurable; no joint measurability in the entrepreneur index is required. In each realization, slot $n$ of buyer $j$ is an available technique exactly when $n$ is below that buyer's realized count, and its buyer, supplier, and productivity are $j$ and the corresponding slot draws.

A _supply chain_ for entrepreneur `$j$` is an infinite sequence of techniques `$(\varphi_k)_{k \ge 0}$` with `$b(\varphi_0) = j$` and `$s(\varphi_k) = b(\varphi_{k+1})$` for every `$k$`; it may cycle. An entrepreneur can produce only if she has at least one supply chain.

Each realization of `$\Phi$` is a weighted directed multigraph whose nodes are the entrepreneurs and whose edges are the techniques, directed from buyer to supplier and weighted by productivity, retaining parallel techniques.

## Sources

- E. Oberfield, "A theory of input–output architecture", *Econometrica* 86(2):559–589, 2018, <https://doi.org/10.3982/ECTA10731>: Section 1 (the environment: preferences, techniques and the production function (1), the random set of techniques, Assumption 1, supply chains) and Section 2 (market structure and countable stability).
