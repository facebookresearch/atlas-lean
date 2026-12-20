# Convolution of independent integer Gaussians along a primitive vector

Let $v\in\mathbb Z^d$ have relatively prime entries, with $d\ge1$, and let $Y_i$ be independent integers drawn from $D_{\mathbb Z,s_i}$, of masses proportional to $\exp(-\pi y^2/s_i^2)$. Fix $0<\delta<1$. If every width satisfies

$$
s_i\ge\sqrt{2}\,\|v\|_\infty\,\eta_{\delta/(2d^2)}(\mathbb Z),
$$

then $\sum_{i=1}^d v_iY_i$ has total variation distance $O(\delta)$ from $D_{\mathbb Z,s}$, where $s^2=\sum_{i=1}^d v_i^2s_i^2$. Here $\eta$ is the smoothing parameter of the integer lattice and $\|v\|_\infty=\max_i|v_i|$.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [The lattice estimate behind scalar Gaussian convolution](convolution-proof.md)

## Sources

- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.2, Lemma 2.5 (scalar convolution).
- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1, Lemma 6 (explicit smoothing parameter) and §4, proof of Lemma 13 (scalar coordinates).
- D. Micciancio and C. Peikert, [“Hardness of SIS and LWE with Small Parameters,”](https://doi.org/10.1007/978-3-642-40041-4_2) CRYPTO 2013, Theorem 3, cited by both papers.
