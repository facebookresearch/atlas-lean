# The evasive LWE assumption

Let the security parameter $n$ range over the natural numbers, and let $m=m(n)$, $m'=m'(n)$ and $q=q(n)\geq 1$, with $m$, $m'$ and the binary bit length of $q$ bounded by a polynomial in $n$. Let $\mathsf{Samp}$ be an efficient sampler outputting a matrix $\mathbf{P}\in\mathbb{Z}_q^{n\times m'}$ and auxiliary information $\mathsf{aux}$ (public-coin if $\mathsf{aux}$ includes the sampler's coins). Its coins are independent uniform bits with a polynomial budget, and one polynomial-time algorithm evaluates the sampler on the unary security parameter and those coins. Draw $\mathbf{B}\in\mathbb{Z}_q^{n\times m}$ together with a private trapdoor by an efficient key generator, independently of $\mathsf{Samp}$, with the marginal distribution of $\mathbf{B}$ negligibly statistically distant from uniform. Let $\mathbf{B}^{-1}(\mathbf{P})$ denote a Gaussian integer preimage $\mathbf{K}\in\mathbb{Z}^{m\times m'}$ with $\mathbf{B}\mathbf{K}=\mathbf{P}$ modulo $q$, sampled efficiently with that trapdoor.

The widths $\sigma_1(n)$, $\sigma_2(n)$ and $\sigma_K(n)$ of the two error laws and the preimage law are positive. Error coordinates are independent centered integer discrete Gaussians, with mass proportional to $\exp(-\pi z^2/\sigma_i(n)^2)$, reduced modulo $q$; error vectors use the LWE module's error-vector construction. Conditional on each generated key and sampler output in their supports, the preimage law assigns each integer matrix in the entire fibre $\{\mathbf{K}:\mathbf{B}\mathbf{K}=\mathbf{P}\bmod q\}$ mass proportional to $\exp(-\pi\|\mathbf{K}\|_F^2/\sigma_K(n)^2)$ and assigns zero mass to matrices outside that fibre. It returns a distinguished failure value exactly when the fibre is empty. There is a positive polynomial cutoff $t(n)$ with $2t(n)<q(n)$, and the probability of failure or of any entry of $\mathbf{K}$ exceeding $t(n)$ in absolute value is negligible. The failure value is encoded in the public preimage views. Key generation and preimage sampling use one fair-bit algorithm each, with almost-sure termination and a negligible polynomial-time overrun probability, on every positive security parameter and every auxiliary word in their polynomial length envelopes. The preimage sampler's supported inputs fit its envelope. The trapdoor is absent from both public views.

The _evasive LWE assumption_ for $\mathsf{Samp}$ is the proposition defined by the following implication: if

$$
(\mathbf{B},\;\mathbf{s}^{\top}\mathbf{B}+\mathbf{e}_1^{\top},\;\mathbf{s}^{\top}\mathbf{P}+\mathbf{e}_2^{\top},\;\mathsf{aux})\approx_c(\mathbf{B},\;\mathbf{c}_1^{\top},\;\mathbf{c}_2^{\top},\;\mathsf{aux})
$$

for independent uniform $\mathbf{s}\in\mathbb{Z}_q^n$, $\mathbf{c}_1\in\mathbb{Z}_q^m$, $\mathbf{c}_2\in\mathbb{Z}_q^{m'}$ and the Gaussian errors just specified, sampled independently of the keys and sampler outputs, then

$$
(\mathbf{B},\;\mathbf{s}^{\top}\mathbf{B}+\mathbf{e}_1^{\top},\;\mathbf{B}^{-1}(\mathbf{P}),\;\mathsf{aux})\approx_c(\mathbf{B},\;\mathbf{c}_1^{\top},\;\mathbf{B}^{-1}(\mathbf{P}),\;\mathsf{aux}).
$$

In both clauses, $\approx_c$ means negligible absolute difference of acceptance probabilities for every distinguisher computed by one uniform polynomial-time algorithm, given the unary security parameter and canonical binary encodings, with any polynomial budget of independent fair bits. This defines the assumption; it does not assert that the implication holds.

## Expansion

Statement prerequisites:

- [Learning with errors](../../hardness-assumptions/learning-with-errors.md)

## Sources

- Hoeteck Wee, "Optimal Broadcast Encryption and CP-ABE from Evasive Lattice Assumptions", EUROCRYPT (2022).
- Rotem Tsabary, "Candidate Witness Encryption from Lattice Techniques", CRYPTO (2022).
- Vinod Vaikuntanathan, Hoeteck Wee, Daniel Wichs, "Witness Encryption and Null-IO from Evasive LWE", ASIACRYPT (2022).
