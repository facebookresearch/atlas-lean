# Preimage distribution and min-entropy of SamplePre

Above the trapdoor smoothing threshold, $\mathsf{SamplePre}$ produces preimages statistically indistinguishable from the conditional discrete Gaussian $D_{\mathbb{Z}^m, s}$, with super-logarithmic preimage min-entropy.

Let $n \ge 1$, $q \ge 2$ be prime, and $m \ge 2 n \log_2 q$. Then for all but at most a $2 q^{-n}$-fraction of matrices $A \in \mathbb{Z}_q^{n \times m}$, and for every basis $T_A$ of $\Lambda_q^\perp(A)$ and width $s \ge \|\widetilde{T_A}\| \cdot \omega(\sqrt{\log m})$:

1. (*Uniformity of forward output*) If $e \leftarrow D_{\mathbb{Z}^m, s}$, then $u = A e \bmod q$ is within statistical distance negligible in $n$ of the uniform distribution on $\mathbb{Z}_q^n$.
2. (*Conditional Gaussian preimages*) For every $u \in \mathbb{Z}_q^n$, the output of $\mathsf{SamplePre}(A, T_A, u, s)$ has negligible statistical distance from the discrete Gaussian $D_{\Lambda_q^u(A), s}$ on the coset $\Lambda_q^u(A)$, and therefore the joint distribution $(u, \mathsf{SamplePre}(A, T_A, u, s))$ for uniform $u \in \mathbb{Z}_q^n$ is statistically close to $(A e \bmod q, e)$ for $e \leftarrow D_{\mathbb{Z}^m, s}$.
3. (*Preimage min-entropy*) For every $u \in \mathbb{Z}_q^n$ and every $e \in \Lambda_q^u(A)$, $D_{\Lambda_q^u(A), s}(e) \le 2^{-\Omega(m)}$, so two independent preimages of the same $u$ coincide with negligible probability.

## Proof sketch

By the smoothing-parameter bound for $\Lambda_q^\perp(A)$ (for all but a $2 q^{-n}$-fraction of $A$, $\eta_\varepsilon(\Lambda_q^\perp(A)) \le \omega(\sqrt{\log m})$), the coset masses $\rho_s(\Lambda_q^u(A)) = \rho_{s, -t}(\Lambda_q^\perp(A))$ are all within $(1 \pm \varepsilon)$ of one another, establishing (1) and the equivalence between marginalizing $u$ uniformly and drawing $e \leftarrow D_{\mathbb{Z}^m, s}$. By the $\mathsf{SampleD}$ theorem, $t + \mathsf{SampleD}(T_A, s, -t)$ is within negligible statistical distance of $t + D_{\Lambda_q^\perp(A), s, -t} = D_{\Lambda_q^u(A), s}$, proving (2). For (3), each point mass on $\Lambda_q^u(A)$ is bounded above by $1 / \rho_s(\Lambda_q^\perp(A)) \le 2^{-\Omega(m)}$ once $s \ge \eta_\varepsilon(\Lambda_q^\perp(A))$.

## Depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [Klein–GPV discrete Gaussian lattice sampler (SampleD)](klein-gpv-discrete-gaussian-sampler.md)
- [Smoothing parameter of a lattice](../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)

## Proof depends on

- [GPV preimage-sampleable lattice trapdoor functions](gpv-preimage-sampleable-trapdoor-function.md)
- [Klein–GPV discrete Gaussian lattice sampler (SampleD)](klein-gpv-discrete-gaussian-sampler.md)
- [Smoothing parameter of a lattice](../lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [A Gaussian reduced modulo a lattice is close to uniform](../lattice-gaussians-and-smoothing-parameter/gaussian-modulo-lattice-is-close-to-uniform.md)
- [The q-ary kernel lattice and short integer solutions](../lattice-gaussians-and-smoothing-parameter/q-ary-kernel-lattice.md)

## Sources

- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Proposition 5.1 and Theorem 5.4 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).
