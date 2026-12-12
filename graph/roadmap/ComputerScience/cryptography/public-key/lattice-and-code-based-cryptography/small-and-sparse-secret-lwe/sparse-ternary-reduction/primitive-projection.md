# Discrete Gaussian projection by a primitive matrix

Let $T\in\mathbb Z^{r\times d}$ satisfy $T\mathbb Z^d=\mathbb Z^r$. Suppose $TT^\top=\alpha^2 I_r$ for $\alpha>0$. Write $L=\{x\in\mathbb Z^d:Tx=0\}$ for the kernel lattice in its real span. For $0<\delta<1$ and $s>0$ with $s\ge\eta_\delta(L)$, the law of $TX$ for $X\sim D_{\mathbb Z^d,s}$ is within $O(\delta)$ in total variation of $D_{\mathbb Z^r,\alpha s}$. Here $D_{\mathbb Z^d,s}$ assigns mass proportional to $\exp(-\pi\|x\|_2^2/s^2)$.

## Proof sketch

Every $y\in\mathbb Z^r$ has a preimage. Its fiber is a translate of $L$. The component of a preimage perpendicular to the kernel is $T^\top y/\alpha^2$, of norm $\|y\|_2/\alpha$. The Gaussian weight therefore factors into the desired weight of $y$ and a shifted kernel mass. Above smoothing, the latter differs from the unshifted mass by a relative $O(\delta)$.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Proof depends on

- [Gaussian masses of the fibers of an integer projection](kernel-coset-masses.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1, Definition 4 and Lemma 8.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.2, Lemma 2.6 and its proof.
