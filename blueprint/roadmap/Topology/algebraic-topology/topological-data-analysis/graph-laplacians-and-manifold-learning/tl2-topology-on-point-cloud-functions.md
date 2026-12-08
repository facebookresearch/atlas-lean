# The TL² transport topology on measure–function pairs

The space $TL^2(D)$ equips pairs $(\mu, f)$ consisting of a Borel probability measure $\mu$ on a bounded domain or compact metric space $(D, d)$ and a function $f \in L^2(D, \mu)$ with an optimal-transport metric comparing discrete point-cloud functions directly to continuum functions.

Let $(D, d)$ be a bounded open subset of $\mathbb{R}^m$ or a compact metric space (such as a compact smooth Riemannian submanifold $M \subset \mathbb{R}^D$), and let $\mathcal{P}_2(D)$ be the space of Borel probability measures on $D$ with finite second moments. Define the space of measure–function pairs

$$TL^2(D) = \bigl\{(\mu, f) : \mu \in \mathcal{P}_2(D),\; f \in L^2(D, \mu)\bigr\}.$$

For any $(\mu, f), (\nu, g) \in TL^2(D)$, define the *$TL^2$ distance* by

$$d_{TL^2}\bigl((\mu, f), (\nu, g)\bigr) = \inf_{\pi \in \Pi(\mu, \nu)} \left(\int_{D \times D} \Bigl(d(x, y)^2 + |f(x) - g(y)|^2\Bigr)\,d\pi(x, y)\right)^{1/2},$$

where $\Pi(\mu, \nu)$ is the set of Borel probability couplings of $\mu$ and $\nu$. Equivalently, $d_{TL^2}((\mu, f), (\nu, g))$ is the $2$-Wasserstein distance on $D \times \mathbb{R}$ between the graph pushforward measures $(\mathrm{id} \times f)_\# \mu$ and $(\mathrm{id} \times g)_\# \nu$. It defines a metric on $TL^2(D)$ that is *not* complete (its metric completion is $\mathcal{P}_2(D \times \mathbb{R})$). When $\mu_n \rightharpoonup \mu$ weakly with transport maps $T_n \colon D \to D$ satisfying $(T_n)_\# \mu = \mu_n$ and $\int_D d(x, T_n(x))^2\,d\mu(x) \to 0$, convergence $(\mu_n, f_n) \to (\mu, f)$ in $TL^2(D)$ holds if and only if $\|f_n \circ T_n - f\|_{L^2(D, \mu)} \to 0$.

## Depends on

- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Monge–Kantorovich existence theorem](../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Proof depends on

- [Wasserstein distance as an infimum over couplings](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-eq-i-inf.md)
- [Monge–Kantorovich existence theorem](../../../../MeasureTheory/optimal-transport/monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Sources

- N. García Trillos and D. Slepčev, [Continuum limit of total variation on point clouds](https://doi.org/10.1007/s00205-015-0929-z), *Archive for Rational Mechanics and Analysis* 220 (2016), 193–241, §3, Definition 3.1, Remarks 3.5–3.6, and Proposition 3.12.
- N. García Trillos and D. Slepčev, [A variational approach to the consistency of spectral clustering](https://doi.org/10.1016/j.acha.2016.09.003), *Applied and Computational Harmonic Analysis* 45 (2018), 239–281, §2.1.
