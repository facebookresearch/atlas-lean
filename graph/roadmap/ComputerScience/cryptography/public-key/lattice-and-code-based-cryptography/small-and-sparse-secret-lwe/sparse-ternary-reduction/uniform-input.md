# Uniform input to the sparse-secret LWE map

Let $q\ge1$ be an integer modulus, $m,n,k,\ell$ positive integers with $1<k<n$, and $\lambda$ the security parameter. Consider the parameter regime in which $\log(q)/2^\ell$ is negligible, $k\log_2(n/k)\ge(\ell+1)\log_2 q+\omega(\log\lambda)$ and $\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m}$. For uniform $B\in\mathbb Z_q^{m\times(n-1)}$, independently of the coins of the sparse-secret map $\varphi$ at width $\sigma$, its output is negligibly close in total variation to

$$
[X,\ Xz+e'\bmod q],\qquad \sigma'=2\sigma\sqrt{k+1}.
$$

Here $X\in\mathbb Z_q^{m\times n}$ is uniform, $z$ is uniform on weight-$k$ integer ternary vectors of length $n$, and $e'$ has $m$ independent entries from $D_{\mathbb Z,\sigma'}$, all three independent. The width condition uses a term growing faster than $\log\lambda$; negligible distance is with respect to $\lambda$.

## Proof sketch

Condition on $a,z$ in the definition of the map. Since $B$ and $s$ are independent and uniform, $[s,sa^\top+B]$ is uniform. The invertible first gadget block and signed permutation therefore make the output's public matrix uniform independently of $G,e$. Its label minus $Xz$ is $e-Gv$, where $v^\top=u^\top Q_{>n}$ and $u=Zz$. In each row the coefficients $(1,-v)$ are primitive. The convolution bound gives squared width $(2\sigma)^2+\sigma^2\|v\|_2^2=4\sigma^2(k+1)$. The proof sums the row errors and averages over $a,z$.

## Depends on

- [The randomized matrix map for sparse-secret LWE](sparse-randomized-map.md)
- [LWE with a prescribed secret distribution](../lwe-with-a-secret-distribution.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Total variation distance between finite measures](../../../../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [A Gaussian-preserving gadget for fixed-weight ternary secrets](sparse-gadget.md)
- [A signed involution taking a sparse secret to its standard support](signed-permutation.md)
- [Convolution of independent integer Gaussians along a primitive vector](gaussian-convolution.md)
- [Smoothing parameter bound from the n-th successive minimum](../../lattice-gaussians-and-smoothing-parameter/smoothing-parameter-successive-minimum-bound.md)
- [Statistical distance of products and with shared public samples](../../../../../../Probability/foundations/statistical-distance-and-couplings/statistical-distance-products-and-shared-samples.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, Lemma 13 and its proof, using §3.1, Lemmas 2 and 6.
