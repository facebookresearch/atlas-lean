# Decision LWE with a shared public matrix and a matrix secret

Fix positive integers $q,d,N,r$ and a Gaussian width $s>0$. Write $\mathbb Z_q=\mathbb Z/q\mathbb Z$. Draw $A\in\mathbb Z_q^{N\times d}$ and $S\in\mathbb Z_q^{d\times r}$ independently and uniformly. Independently draw the entries of $E\in\mathbb Z^{N\times r}$ from $D_{\mathbb Z,s}$, whose mass at $j$ is proportional to $\exp(-\pi j^2/s^2)$. The matrix-secret LWE distribution is

$$
[A,\ AS+E\bmod q]\in\mathbb Z_q^{N\times(d+r)}.
$$

The decision comparison is uniform on the same space. The $r$ secret columns all use the **same** $A$. For $r=1$ this is vector-secret LWE with $N$ samples in dimension $d$.

## Depends on

- [Decision learning-with-errors assumption](../../../hardness-assumptions/learning-with-errors.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)

## Proof depends on

None.

## Sources

- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.4, Definition 2.8.
- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.2, Definition 5 (transpose convention).
