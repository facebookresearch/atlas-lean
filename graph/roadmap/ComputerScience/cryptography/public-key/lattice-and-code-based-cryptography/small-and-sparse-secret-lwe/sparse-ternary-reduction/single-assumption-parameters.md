# The fixed sample count in the sparse-secret reduction

Track the passage from one vector-secret decision LWE assumption to the two matrix-secret assumptions used in the sparse-secret reduction. Fix positive integers $q,n,m,\ell,k$ with $1<k<n$, a security parameter $\lambda$, and $\sigma,\epsilon>0$. Corollary 4 assumes $\log(q)/2^\ell=\operatorname{negl}(\lambda)$, $\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m}$, and $k\log_2(n/k)\ge(\ell+1)\log_2q+\omega(\log\lambda)$. Write $(d,N,r,w)$ for dimension $d$, number of public samples $N$, number of uniform secret columns $r$, and integer Gaussian error width $w$, all at the same modulus $q$. In Corollary 4 the starting parameters are $(\ell,n,1,\sigma)$, while Theorem 5 uses both

$$
(\ell,n-1,m,\sigma)\qquad\text{and}\qquad(\ell+1,n+1,m,2\sigma).
$$

A complete expansion must account for both sample counts as well as the change in dimension and width. The column hybrid accounts for the factor $m$ in the advantage, at fixed sample count. Theorem 5 also uses two statistical comparisons for the same randomized map: uniform input gives the sparse-secret law up to negligible distance, and the matrix-input comparison must relate the map's other output to the second matrix-secret label law. Track both comparisons when passing from the starting advantage $\epsilon$ at time $T+\operatorname{poly}(n,m,q,\lambda)$ to the target advantage $2m\epsilon+\operatorname{negl}(\lambda)$ at time $T$. The target has $m$ samples in dimension $n$, a uniform weight-$k$ ternary secret and width $2\sigma\sqrt{k+1}$.

## Depends on

- [Decision LWE with a shared public matrix and a matrix secret](matrix-secret-lwe.md)
- [LWE with a prescribed secret distribution](../lwe-with-a-secret-distribution.md)
- [Distinguishing advantage](../../../../security-games/games-and-advantages/advantage.md)
- [Negligible advantage](../../../../security-games/asymptotic-security/negligible-adv.md)

## Proof depends on

- [From vector-secret to matrix-secret decision LWE](column-hybrid.md)
- [Convolution of independent integer Gaussians along a primitive vector](gaussian-convolution.md)
- [Uniform input to the sparse-secret LWE map](uniform-input.md)
- [The matrix-input comparison in sparse-secret LWE](matrix-input-comparison.md)

## Sources

- A. Gupte, N. Vafa and V. Vaikuntanathan, “Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures,” [FOCS 2022](https://doi.org/10.1109/FOCS54457.2022.00112); numbering from the [full version, arXiv:2204.02550v3](https://arxiv.org/abs/2204.02550v3), §4, Theorem 5 and Corollary 4, including their proofs.
- D. Micciancio, [“On the Hardness of Learning With Errors with Binary Secrets,”](https://doi.org/10.4086/toc.2018.v014a013) *Theory of Computing* 14(13), 2018, §2.4, Lemma 2.9 and §3, Corollary 3.4.
