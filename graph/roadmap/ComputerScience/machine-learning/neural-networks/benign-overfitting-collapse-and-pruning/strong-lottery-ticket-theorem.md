# Strong lottery ticket theorem: pruning random networks suffices

Every bounded-weight bias-free ReLU network of depth l is approximated uniformly on the unit ball by a subnetwork of a random network of depth 2l and polynomial width, obtained by pruning weights only, with no training.

**Theorem (strong lottery ticket theorem).** For a depth $l \ge 2$ and width $n$, a bias-free ReLU network $G : \mathbb{R}^d \to \mathbb{R}$ is $G = G^{(l)} \circ \cdots \circ G^{(1)}$ with $G^{(1)}(x) = \sigma(W^{G(1)} x)$, $G^{(i)}(x) = \sigma(W^{G(i)} x)$ for $1 < i < l$ and $G^{(l)}(x) = W^{G(l)} x$, where $\sigma(t) = \max\{t, 0\}$ coordinatewise, $W^{G(1)}$ has input dimension $d$, the hidden layers have width $n$, and the output is scalar. A weight-subnetwork of $G$ is obtained by multiplying each $W^{G(i)}$ entrywise by a $0/1$ mask. Fix $\varepsilon, \delta \in (0, 1)$ and let $\mathcal{X} = \{ x \in \mathbb{R}^d : \|x\| \le 1 \}$. (For $l = 1$ the network is the linear map $x \mapsto W^{G(1)} x$ with $W^{G(1)} \in \mathbb{R}^{1 \times d}$, and the same statement holds with that convention.) Let $F$ be a bias-free ReLU network of depth $l$ and width $n$ of this form with

$$
\| W^{F(i)} \|_2 \le 1 \quad \text{and} \quad \| W^{F(i)} \|_{\max} \le \frac{1}{\sqrt{n_{\mathrm{in}}}} \qquad (1 \le i \le l),
$$

where $n_{\mathrm{in}} = d$ for $i = 1$ and $n_{\mathrm{in}} = n$ for $i > 1$. Let $G$ be a bias-free ReLU network of depth $2l$ and width $\operatorname{poly}(d, n, l, 1/\varepsilon, \log(1/\delta))$ with all weights drawn independently from the uniform distribution on $[-1, 1]$. Then with probability at least $1 - \delta$ there is a weight-subnetwork $\widetilde G$ of $G$ with

$$
\sup_{x \in \mathcal{X}} \bigl| \widetilde G(x) - F(x) \bigr| \le \varepsilon ,
$$

and $\widetilde G$ has $O(d n + n^2 l)$ nonzero weights.

## Expansion

For a target weight zero all its paths are masked. Each nonzero target weight $w$ is approximated by pruning a two-layer gadget, using $w x_j = \sigma(w x_j) - \sigma(-w x_j)$. A random hidden unit with input weight $v$ and output weight $u$ is kept for the first term if $v$ has the sign of $w$, $u > 0$ and $u |v|$ is close to $|w|$, so that $u \, \sigma(v x_j)$ is close to $\sigma(w x_j)$; a second unit with the opposite signs is kept for the other term. A polynomial number of random candidates guarantees, with high probability, a good pair of units for every nonzero target weight. Errors are propagated through the layers using the operator-norm and entrywise weight bounds. The construction needs bias-free layers, since masking preserves the positive homogeneity used in the gadget. Pages needed: the ReLU identity for linear maps, the random-subset-sum or nearest-candidate approximation lemma, the single-layer pruning construction, and the layerwise error propagation bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Malach, G. Yehudai, S. Shalev-Shwartz and O. Shamir, *Proving the lottery ticket hypothesis: pruning is all you need*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119, 6682-6691, 2020; numbering of arXiv:2002.00585v1, Theorem 2.1. <https://arxiv.org/abs/2002.00585v1>
