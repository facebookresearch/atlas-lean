# The randomized matrix map for sparse-secret LWE

Fix an integer modulus $q\ge1$, positive integers $m,n,k$ with $1<k<n$, and $s_0>0$. Let $Q$ be the $n\times(2n+5)$ sparse gadget matrix. Given $B\in\mathbb Z_q^{m\times(n-1)}$, sample independently:

- $z$ uniformly among the vectors in $\{-1,0,1\}^n$ of weight $k$;
- $s\in\mathbb Z_q^m$ and $a\in\mathbb Z_q^{n-1}$ uniformly;
- $e\in\mathbb Z^m$ and $G\in\mathbb Z^{m\times(n+5)}$ with independent centered integer Gaussian entries of widths $2s_0$ and $s_0$, respectively.

Take $Z=Z(z)$ from the signed-permutation construction taking $z$ to the vector with ones in the first $k$ coordinates. The map outputs the following matrix, with all entries read modulo $q$ and brackets denoting concatenation of columns:

$$
\varphi(B)=\bigl[\,[s,\;sa^\top+B,\;G]Q^\top Z,\ s+e\,\bigr]\in\mathbb Z_q^{m\times(n+1)}.
$$

## Depends on

- [A Gaussian-preserving gadget for fixed-weight ternary secrets](sparse-gadget.md)
- [A signed involution taking a sparse secret to its standard support](signed-permutation.md)
- [Fixed Weight Secrets](../fixed-weight-secrets.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)

## Proof depends on

None.

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, Definition 12 and Lemmas 11–12.
