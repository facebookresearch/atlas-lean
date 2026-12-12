# Margin-based active learning of linear separators

Balcan, Broder and Zhang showed that margin-based active learning learns homogeneous linear separators under the uniform distribution on the sphere with a number of labels logarithmic in one over epsilon, an exponential improvement over passive learning.

**Theorem (Balcan–Broder–Zhang, 2007).** Let $D$ be the uniform distribution on the unit sphere $S^{d-1} \subset \mathbb{R}^d$, $d \ge 2$, and let the target be a homogeneous linear separator $x \mapsto \mathrm{sign}(\langle w^*, x \rangle)$ with $\|w^*\| = 1$, labels being noiseless (realizable case). The margin-based active learning algorithm, which in round $k$ requests labels only for points with $|\langle w_k, x \rangle| \le b_k$ for the current hypothesis $w_k$ and a margin $b_k \approx 2^{-k}/\sqrt d$, outputs with probability at least $1 - \delta$ a vector $w$ with $\Pr_{x \sim D}[\mathrm{sign}\langle w, x \rangle \ne \mathrm{sign}\langle w^*, x \rangle] \le \varepsilon$ after requesting

$$
O\left(d\log\frac1\varepsilon\left(\log d + \log\log\frac1\varepsilon + \log\frac1\delta\right)\right)
$$

labels, for $\varepsilon, \delta \in (0, 1/2)$, while passive learning requires $\Omega(d/\varepsilon)$ labeled examples in this setting. The source also treats label noise of Tsybakov type, with label complexities and parameter ranges stated there; only the realizable statement is claimed here.

## Expansion

Under the uniform distribution on the sphere, the disagreement between two homogeneous separators is $\theta/\pi$, where $\theta$ is the angle between them. Disagreements are not confined to a thin band: points far from both hyperplanes can disagree, the disagreement wedge reaching margins up to $\sin\theta$. What holds is a tail lemma on probability mass: if $w_k$ and a candidate $w$ both have angle at most $\beta_k$ to $w^*$, the probability that $|\langle w_k, x \rangle| > b_k$ and the two separators disagree at $x$ is at most a small constant times $\beta_k$, for a band half-width $b_k$ of order $\beta_k\sqrt{\log(\cdot)}/\sqrt d$ chosen in the source, because the density of $\langle w_k, x \rangle$ concentrates at scale $1/\sqrt d$. In round $k$ the algorithm therefore requests labels only inside the band, which has probability $\Theta(\sqrt d\,b_k)$, and learns a separator with small error relative to the conditional distribution on the band, using $O(d + \log(1/\delta_k))$ labels by VC theory; combined with the tail lemma for the region outside the band, this halves the angle bound. After $O(\log(1/\varepsilon))$ rounds the error is at most $\varepsilon$.

Key unstated prerequisites needed before this node is ready for formalization:

- Geometry of homogeneous linear separators under the uniform distribution on the sphere.
- Band (margin) localization and conditional VC sample complexity.
- Bounded and Tsybakov noise conditions.

## Depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)

## Proof depends on

- [The epsilon-net theorem](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/epsilon-net-theorem.md)
- [The perceptron converges](../../../online-learning-and-boosting/perceptron/train-converges.md)

## Sources

- M.-F. Balcan, A. Broder and T. Zhang, "Margin based active learning", Proceedings of the 20th Annual Conference on Learning Theory (COLT 2007), Lecture Notes in Computer Science 4539, 35–50, [doi:10.1007/978-3-540-72927-3_5](https://doi.org/10.1007/978-3-540-72927-3_5) (main theorem for the realizable case and its noisy extensions).
