# Triangle convex-hull relaxation of an unstable ReLU neuron

On an unstable pre-activation interval $[l, u]$ with $l < 0 < u$, the closed convex hull of the ReLU graph $\{(z, \operatorname{ReLU}(z)) : z \in [l, u]\}$ is the exact triangle $y \ge 0$, $y \ge z$, and $y \le \frac{u}{u - l}(z - l)$.

Let $l < 0 < u$ be real numbers (so $u - l > 0$), and consider the graph of the scalar ReLU activation on $[l, u]$,

$$
\mathcal{G}_{[l, u]} = \bigl\{(z, \max(z, 0)) : z \in [l, u]\bigr\} \subseteq \mathbb{R}^2.
$$

Define the closed triangle

$$
\mathcal{T}_{[l, u]} = \left\{(z, y) \in \mathbb{R}^2 : y \ge 0,\; y \ge z,\; y \le \frac{u}{u - l}(z - l)\right\}.
$$

The convex hull of $\mathcal{G}_{[l, u]}$ and the closure of that hull both equal $\mathcal{T}_{[l, u]}$. The triangle $\mathcal{T}_{[l, u]}$ is the convex hull of $(l, 0)$, $(0, 0)$ and $(u, u)$, and these three points are exactly its extreme points.

## Sources

- R. Ehlers, *Formal verification of piece-wise linear feed-forward neural networks*, Automated Technology for Verification and Analysis (ATVA 2017), Lecture Notes in Computer Science 10482, Springer, 2017, 269–286, Section 3 (not read; unverified). <https://doi.org/10.1007/978-3-319-68167-2_19>
- E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer adversarial polytope*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 5286–5295, Section 3 (not read; unverified). <https://proceedings.mlr.press/v80/wong18a.html>
