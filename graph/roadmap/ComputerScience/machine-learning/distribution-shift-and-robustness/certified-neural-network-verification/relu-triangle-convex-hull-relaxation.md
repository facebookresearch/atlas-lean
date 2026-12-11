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

Then $\operatorname{conv}(\mathcal{G}_{[l, u]}) = \mathcal{T}_{[l, u]}$. In particular, $\mathcal{T}_{[l, u]}$ is the tightest single-neuron linear relaxation of an unstable ReLU unit on $[l, u]$, with vertices $(l, 0)$, $(0, 0)$, and $(u, u)$.

**Proof.** The set $\mathcal{G}_{[l, u]}$ is the union of the two closed segments joining $(l, 0)$ to $(0, 0)$ and $(0, 0)$ to $(u, u)$, so its convex hull is the triangle with vertices $(l, 0)$, $(0, 0)$, and $(u, u)$. The three bounding lines through these pairs of vertices are $y = 0$, $y = z$, and $y = \frac{u}{u - l}(z - l)$, and each third vertex satisfies the strict inequality on the interior side because $l < 0 < u$.

## Depends on

- [Interval bound propagation for feedforward neural networks](interval-bound-propagation-for-affine-and-monotone-layers.md)

## Proof depends on

- [Interval bound propagation for feedforward neural networks](interval-bound-propagation-for-affine-and-monotone-layers.md)

## Sources

- R. Ehlers, *Formal verification of piece-wise linear feed-forward neural networks*, Automated Technology for Verification and Analysis (ATVA 2017), Lecture Notes in Computer Science 10482, Springer, 2017, 269–286, Section 3. <https://doi.org/10.1007/978-3-319-68167-2_19>
- E. Wong and J. Z. Kolter, *Provable defenses against adversarial examples via the convex outer adversarial polytope*, Proceedings of the 35th International Conference on Machine Learning (ICML 2018), PMLR 80, 5286–5295, Section 3. <https://proceedings.mlr.press/v80/wong18a.html>
