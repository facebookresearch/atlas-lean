# GPV preimage-sampleable lattice trapdoor functions

A GPV preimage-sampleable trapdoor function evaluates the $q$-ary linear map $f_A(e) = A e \bmod q$ on discrete Gaussian inputs and uses a short basis trapdoor of $\Lambda_q^\perp(A)$ to sample preimages from the exact conditional Gaussian coset.

Let $n \ge 1$, let $q = \mathrm{poly}(n)$ be prime, let $m \ge 5 n \log_2 q$ (GPV Proposition 5.3; later refined to $m = O(n \log q)$ by Micciancio–Peikert), and let $s > 0$. A *GPV preimage-sampleable trapdoor function (PSF)* family consists of three algorithms:

- $\mathsf{TrapGen}(1^n)$: outputs a matrix $A \in \mathbb{Z}_q^{n \times m}$ statistically close to uniform together with a short basis $T_A$ of the $q$-ary kernel lattice $\Lambda_q^\perp(A) = \{x \in \mathbb{Z}^m : A x \equiv 0 \pmod q\}$ satisfying $\|\widetilde{T_A}\| \le L$ for a polynomially bounded threshold $L$.
- $f_A(e)$: for $e \in \mathbb{Z}^m$ (sampled from input distribution $D_{\mathbb{Z}^m, s}$), outputs the syndrome $u = A e \bmod q \in \mathbb{Z}_q^n$.
- $\mathsf{SamplePre}(A, T_A, u, s)$: given a target $u \in \mathbb{Z}_q^n$, finds any integer vector $t \in \mathbb{Z}^m$ satisfying $A t \equiv u \pmod q$ (by linear algebra over $\mathbb{Z}_q$), runs $v \leftarrow \mathsf{SampleD}(T_A, s, -t)$ on $\Lambda_q^\perp(A)$, and outputs

$$
e = t + v \in \Lambda_q^u(A) = \{x \in \mathbb{Z}^m : A x \equiv u \pmod q\}.
$$

The coset $\Lambda_q^u(A) = t + \Lambda_q^\perp(A)$ is independent of the choice of particular solution $t$.

## Depends on

- [The q-ary kernel lattice and short integer solutions](../lattice-gaussians-and-smoothing-parameter/q-ary-kernel-lattice.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Klein–GPV discrete Gaussian lattice sampler (SampleD)](klein-gpv-discrete-gaussian-sampler.md)

## Proof depends on

- [The q-ary kernel lattice and short integer solutions](../lattice-gaussians-and-smoothing-parameter/q-ary-kernel-lattice.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Klein–GPV discrete Gaussian lattice sampler (SampleD)](klein-gpv-discrete-gaussian-sampler.md)

## Sources

- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Proposition 5.3 and Section 5.3 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).
- D. Micciancio and C. Peikert, "Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller", *EUROCRYPT 2012*, LNCS 7237 ([DOI 10.1007/978-3-642-29011-4_41](https://doi.org/10.1007/978-3-642-29011-4_41)).
