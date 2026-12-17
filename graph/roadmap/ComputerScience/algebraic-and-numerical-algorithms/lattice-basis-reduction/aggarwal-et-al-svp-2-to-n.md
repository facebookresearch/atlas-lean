# Aggarwal–Dadush–Regev–Stephens-Davidowitz 2^n SVP by discrete Gaussian sampling

Aggarwal, Dadush, Regev and Stephens-Davidowitz solve the shortest vector problem on $n$-dimensional lattices in $2^{n+o(n)}$ time by a randomized algorithm that samples from the discrete Gaussian distribution at arbitrary widths by repeatedly averaging pairs of samples.

**Theorem (Aggarwal, Dadush, Regev and Stephens-Davidowitz, 2015).** There is a randomized algorithm that, given a basis $B \in \mathbb{Q}^{n \times n}$ of a full-rank lattice $L \subseteq \mathbb{R}^n$ with $n \ge 1$, always halts and outputs either a nonzero lattice vector $v \in L \setminus \{0\}$ or a failure symbol $\bot$, such that with probability at least $1/2$ the output is a vector $v \in L \setminus \{0\}$ with $\|v\| = \lambda_1(L) = \min\{\|u\| : u \in L \setminus \{0\}\}$ (Euclidean norm), using

$$
2^{n + o(n)} \cdot \operatorname{poly}(\beta)
$$

time and space, where $\beta$ is the bit length of $B$. Running it $n$ times independently and returning the shortest of the nonzero vectors produced (and $\bot$ only if every run returns $\bot$) yields a shortest nonzero vector with probability at least $1 - 2^{-n}$ within the same bound, since every returned candidate is a nonzero lattice vector and so none is shorter than $\lambda_1(L)$.

## Expansion

The algorithm samples from the discrete Gaussian $D_{L, s}$, the distribution on $L$ with probability proportional to $\rho_s(x) = e^{-\pi \|x\|^2/s^2}$. At very large width $s$ (a $2^{O(n)}$ factor above the Gram–Schmidt lengths of an LLL-reduced basis) independent samples are produced by Klein's sampler. The key step lowers the width from $s$ to $s/\sqrt 2$: given a list of independent samples from $D_{L, s}$, bucket them by their coset $c \in L/2L$ and output averages $(x + y)/2$ of disjoint pairs from the same bucket. Averages of same-coset pairs lie in $L$, and by the identity $\|x\|^2 + \|y\|^2 = \tfrac12\|x + y\|^2 + \tfrac12\|x - y\|^2$ their distribution is $D_{L, s/\sqrt 2}$ provided the number of pairs taken from each coset is chosen by the source's rejection procedure (the square sampler), which targets the coset masses $\rho_s(c)^2$ rather than the observed bucket counts. The number of retained samples therefore depends on the coset masses $\rho_s(L \cap c)$, not merely on the number of nonempty buckets; the source's combiner lemma bounds this retention for its parameter choices, so that starting from $2^{n + o(n)}$ samples the losses over all width-halving steps stay within the stated budget.

For SVP, the source does not run the width-halving all the way down blindly: it uses discrete Gaussian sampling at widths below the smoothing parameter on suitable sublattices and cosets and a reduction that extracts a shortest nonzero vector from such samples, again with $2^{n + o(n)}$ samples. Each run outputs only vectors that it has verified to be nonzero lattice vectors (lattice membership is checked with the basis, nonzeroness directly), and $\bot$ otherwise, which makes the amplification in the theorem sound.

Key unstated prerequisites needed before this node is ready for formalization:

- The discrete Gaussian $D_{L, s}$, Gaussian masses of cosets, and tail and mass bounds above and below the smoothing parameter.
- Klein-type sampling at widths a $2^{O(n)}$ factor above the Gram–Schmidt lengths of an LLL-reduced basis.
- The square-sampler (combiner) lemma: averaging same-coset pairs of $D_{L,s}$ samples with coset-mass-dependent rejection yields independent $D_{L, s/\sqrt2}$ samples, with the retention bound of the source for its parameters.
- The source's reduction from exact SVP to discrete Gaussian sampling below smoothing.

## Depends on

- [Shortest vector, independent vectors and guaranteed distance decoding problems](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/svp-sivp-givp-and-gdd.md)

## Proof depends on

- [Shortest vector, independent vectors and guaranteed distance decoding problems](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/svp-sivp-givp-and-gdd.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Smoothing parameter of a lattice](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter.md)
- [The Lenstra–Lenstra–Lovász algorithm](the-lenstralenstralovasz-algorithm.md)

## Sources

- D. Aggarwal, D. Dadush, O. Regev and N. Stephens-Davidowitz, "Solving the Shortest Vector Problem in $2^n$ Time Using Discrete Gaussian Sampling", Proceedings of the Forty-Seventh Annual ACM Symposium on Theory of Computing (STOC 2015), 733–742, [https://doi.org/10.1145/2746539.2746606](https://doi.org/10.1145/2746539.2746606) (main theorem on SVP in $2^{n+o(n)}$ time and space, stated in Section 1; the discrete Gaussian combiner (square sampler) and its analysis in the body of the paper).
