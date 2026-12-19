# The evasive LWE assumption

At security parameter $n \in \mathbb N$, let $m, m'$ be dimensions and $q > 0$ a modulus, with one polynomial in $n$ bounding both dimensions and the binary length of $q$. Let $\mathsf{Samp}$ be a sampler outputting a matrix $\mathbf{P}\in\mathbb{Z}_q^{n\times m'}$ and auxiliary information $\mathsf{aux}$, computed by one polynomial-time evaluator from unary $n$ and polynomially many fair bits (public-coin if $\mathsf{aux}$ includes those bits). Independently, a key generator outputs $\mathbf{B}\in\mathbb{Z}_q^{n\times m}$ with a private trapdoor, the law of $\mathbf B$ being negligibly close to uniform in statistical distance. Let $\mathbf s \in \mathbb Z_q^n$ be a uniform secret row, independent of the keys and of the sampler, and $\mathbf e_1, \mathbf e_2$ independent error rows of lengths $m, m'$, with independent centred integer Gaussian entries reduced modulo $q$ (mass at $z$ proportional to $\exp(-\pi z^2/w_i^2)$, $w_i > 0$); let $\mathbf c_1, \mathbf c_2$ be fresh uniform rows of the same lengths. Let $\mathbf{K} = \mathbf{B}^{-1}(\mathbf{P})$ be the output of the trapdoor preimage sampler: failure on an empty fibre, and otherwise an integer matrix with $\mathbf{B}\mathbf{K}=\mathbf{P} \pmod q$ whose law on the fibre has mass proportional to $\exp(-\pi\lVert \mathbf K\rVert_F^2/w_K^2)$, $w_K > 0$; for a positive polynomial cutoff $t$ with $2t(n) < q$, failure or an entry larger than $t(n)$ in absolute value has negligible probability. Key generation and preimage sampling each use one fair-bit algorithm that halts almost surely and exceeds polynomial time only with negligible probability.

The *evasive LWE assumption* for $\mathsf{Samp}$ (in this public-matrix form with an independent uniform secret) states: if

$$
(\mathbf{B},\;\mathbf{s}^{\top}\mathbf{B}+\mathbf{e}_1^{\top},\;\mathbf{s}^{\top}\mathbf{P}+\mathbf{e}_2^{\top},\;\mathsf{aux})\approx_c(\mathbf{B},\;\mathbf{c}_1^{\top},\;\mathbf{c}_2^{\top},\;\mathsf{aux}),
$$

then

$$
(\mathbf{B},\;\mathbf{s}^{\top}\mathbf{B}+\mathbf{e}_1^{\top},\;\mathbf{K},\;\mathsf{aux})\approx_c(\mathbf{B},\;\mathbf{c}_1^{\top},\;\mathbf{K},\;\mathsf{aux}),
$$

where $\approx_c$ means that every uniform polynomial-time distinguisher, on unary $n$ and canonically encoded inputs and with any polynomial budget of fair bits, has a negligible difference in acceptance probability.

## Related topics

- [Learning with errors](../../hardness-assumptions/learning-with-errors.md): the decision LWE assumption for a class of distinguisher families, that every admissible family has negligible advantage in distinguishing $(A, As + e)$ from uniform $(A, u)$.

## Sources

- Hoeteck Wee, "Optimal Broadcast Encryption and CP-ABE from Evasive Lattice Assumptions", EUROCRYPT (2022), for a related public-matrix assumption.
- Rotem Tsabary, "Candidate Witness Encryption from Lattice Techniques", CRYPTO (2022), for a related formulation.
- Vinod Vaikuntanathan, Hoeteck Wee, Daniel Wichs, "Witness Encryption and Null-IO from Evasive LWE", ASIACRYPT (2022), §§1.3 and 3, equations (3)–(4), for comparison: their own games hide the matrix and use a jointly sampled secret.
