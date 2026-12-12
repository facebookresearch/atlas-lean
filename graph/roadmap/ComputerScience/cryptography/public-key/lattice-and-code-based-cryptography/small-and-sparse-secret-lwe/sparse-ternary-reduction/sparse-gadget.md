# A Gaussian-preserving gadget for fixed-weight ternary secrets

Let $1<k<n$ be integers, let $e_i$ denote the $i$th standard basis vector of $\mathbb Z^n$, and put $u=\sum_{i=1}^k e_i$. There is a matrix $Q\in\mathbb Z^{n\times(2n+5)}$, computable in time polynomial in $n$, with the following properties. Write $Q_{[j]}$ for the first $j$ columns and $Q_{>j}$ for all columns after them.

- $Q_{[n]}$ is invertible over $\mathbb Z$ and $u^\top Q_{[n]}=e_1^\top$.
- For $v^\top=u^\top Q_{>n}$, one has $\|v\|_2=2\sqrt{k}$ and $\|v\|_\infty=2$.
- Let $\lambda$ be the security parameter and $t\ge1$ the error-scaling parameter. For $s\ge\sqrt{6}\sqrt{\omega(\log\lambda)+\ln n+\ln t}$, the image of $D_{\mathbb Z^{2n+4},s}$ under $Q_{>1}$ has total variation distance $\operatorname{negl}(\lambda)/t$ from $D_{\mathbb Z^n,2s}$. Here $D_{\mathbb Z^d,s}$ is the centered lattice Gaussian of width $s$, $\omega(\log\lambda)$ grows faster than $\log\lambda$, and $\operatorname{negl}(\lambda)$ decays faster than every inverse polynomial.

## Construction and proof sketch

For $1\le j<n$, take columns $X_j=e_{j+1}-e_j$ and $Y_j=e_{j+1}+e_j$, except that $X_k=Y_k=e_{k+1}$. Gupte, Vafa and Vaikuntanathan use

$$
Q=[e_1, X,-e_n,Y,e_n,e_1,e_1,e_k,e_k].
$$

The first block is unitriangular. The tail paired with $u$ has $k-1$ entries equal to two and four equal to one. For $T=Q_{>1}$, the proof shows $T\mathbb Z^{2n+4}=\mathbb Z^n$ and $TT^\top=4I_n$. It exhibits $n+4$ independent integer kernel vectors of length at most $\sqrt6$ and applies the successive-minimum smoothing bound and the primitive projection lemma.

## Depends on

- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [Smoothing parameter bound from the n-th successive minimum](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter-successive-minimum-bound.md)
- [Discrete Gaussian projection by a primitive matrix](primitive-projection.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, Definition 11 and Lemma 11 (construction and proof); §3.1, Lemmas 2 and 8.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.3, Lemma 2.7, for the preceding full-weight gadget.
