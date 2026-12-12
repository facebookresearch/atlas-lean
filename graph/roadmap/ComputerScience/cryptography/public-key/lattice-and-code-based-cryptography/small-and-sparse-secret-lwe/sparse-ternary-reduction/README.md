# The reduction to sparse ternary LWE

The weight of the secret, rather than its ambient dimension, determines the noise width in Gupte, Vafa and Vaikuntanathan's reduction. They start with decision learning with errors (LWE), which compares noisy linear measurements with uniform data. The target has $m$ measurements in dimension $n$ and a secret drawn uniformly from the integer vectors in $\{-1,0,1\}^n$ with exactly $k$ nonzero entries. Its Gaussian error width is $\sigma'=2\sigma\sqrt{k+1}$, where $\sigma$ is the starting width.

## The parameters

In Corollary 4 the starting distribution has $n$ samples, dimension $\ell$, modulus $q$ and one uniform secret in $\mathbb Z_q^\ell$, where $\mathbb Z_q=\mathbb Z/q\mathbb Z$. For $1<k<n$ and security parameter $\lambda$, the numerical conditions are

$$
\frac{\log q}{2^\ell}=\operatorname{negl}(\lambda),\qquad
\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m},\qquad
k\log_2(n/k)\ge(\ell+1)\log_2 q+\omega(\log\lambda).
$$

The corollary compares a starting time bound $T+\operatorname{poly}(n,m,q,\lambda)$ and distinguishing advantage $\epsilon$ with target time $T$ and advantage $2m\epsilon+\operatorname{negl}(\lambda)$. Both decision comparisons are against uniform data of the same shape. Here $\operatorname{negl}(\lambda)$ decays faster than any inverse polynomial, and $\omega(\log\lambda)$ grows faster than $\log\lambda$.

The entropy in Lemma 10 is that of the integer vector. At $q=2$ the two signs coincide after reduction modulo $q$. As an example of the numerical restriction, at $n=512$ and $k=20$ the lower bound $k\log_2(n/k)$ is about $94$ bits. With $\log_2q=10$, even before accounting for the asymptotic slack, this allows only $\ell\le8$. It bounds the parameters covered by the reduction, not the security of a particular instance.

## How the comparison works

The authors adapt Micciancio's binary-secret reduction. Their map $\varphi$ has two inputs to compare: a uniform matrix $U$ and the noisy label matrix $B_1$ of matrix-secret LWE with $n-1$ samples, dimension $\ell$, $m$ secret columns and width $\sigma$. The second matrix-secret distribution, with label matrix $B_2$, has $n+1$ samples, dimension $\ell+1$, $m$ secret columns and width $2\sigma$. These sample counts are not the secret dimensions.

Lemma 13 compares $\varphi(U)$ statistically with sparse-secret LWE. Lemma 14 concerns the statistical comparison of $\varphi(B_1)$ with $B_2$. Theorem 5 joins these comparisons using *two* computational assumptions, one for each matrix-secret distribution against uniform: the public sample matrix is discarded before comparing the labels. An advantage of $2\epsilon$ at time $T$ at the sparse end yields one of two gaps of at least $\epsilon$, up to the statistical losses. The theorem assumes that neither matrix-secret distribution can be distinguished from uniform with advantage $\epsilon-\operatorname{negl}(\lambda)$ in time $T+\operatorname{poly}(n,m,\log q,\log\lambda)$. The vector-to-matrix hybrid in Corollary 4 accounts for the factor $m$, not a change in the number of samples.

## The secret and the gadget

- [Min-entropy of a fixed-weight ternary secret](sparse-secret-entropy.md)
- [A signed involution taking a sparse secret to its standard support](signed-permutation.md)
- [A Gaussian-preserving gadget for fixed-weight ternary secrets](sparse-gadget.md)

## Gaussian estimates

- [Discrete Gaussian projection by a primitive matrix](primitive-projection.md)
- [Gaussian masses of the fibers of an integer projection](kernel-coset-masses.md)
- [Convolution of independent integer Gaussians along a primitive vector](gaussian-convolution.md)
- [The lattice estimate behind scalar Gaussian convolution](convolution-proof.md)

## The two input distributions

- [Decision LWE with a shared public matrix and a matrix secret](matrix-secret-lwe.md)
- [From vector-secret to matrix-secret decision LWE](column-hybrid.md)
- [The randomized matrix map for sparse-secret LWE](sparse-randomized-map.md)
- [Uniform input to the sparse-secret LWE map](uniform-input.md)
- [Probability of a nonprimitive uniform vector modulo an integer](primitive-column.md)
- [The matrix-input comparison in sparse-secret LWE](matrix-input-comparison.md)
- [The fixed sample count in the sparse-secret reduction](single-assumption-parameters.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §3.1–3.2 and §4, Definitions 10–12, Lemmas 10–14, Theorem 5 and Corollary 4.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §§2–3, especially Lemmas 2.5 and 2.9.
