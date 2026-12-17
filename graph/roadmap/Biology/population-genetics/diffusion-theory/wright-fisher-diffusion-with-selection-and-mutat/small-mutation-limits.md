# Small-mutation limits of stationary laws

Burden and Griffiths (2019, Section 2) consider the neutral $d$-allele Wright–Fisher diffusion with backward generator

$$\mathcal L = \frac12\sum_{i,j=1}^dx_i(\delta_{ij} - x_j)\frac{\partial^2}{\partial x_i\partial x_j} + \sum_{i,j=1}^d\gamma_{ji}x_j\frac{\partial}{\partial x_i}, \qquad \gamma_{ij} = \frac\theta2(P_{ij} - \delta_{ij}),$$

with total mutation rate $\theta/2$ and an irreducible mutation transition matrix $P$ with stationary distribution $\pi$ (their equation (1)), and write $p(\boldsymbol n; \theta)$ for the probability of the type configuration $\boldsymbol n$ of a sample of $n$ genes taken from the stationary distribution. Their Theorem 1 states that, as $\theta \to 0$, for each type $a$,

$$p(n\boldsymbol e_a; \theta) = \pi_a\Bigl(1 - \theta(1 - P_{aa})\sum_{l=1}^{n-1}\frac1l\Bigr) + O(\theta^2)$$

(their equation (7)). In particular, for every $n$ a stationary sample is, with probability tending to $\pi_a$, monomorphic of type $a$. The following consequence is derived here: since the sampling probabilities are the moments $\binom{n}{\boldsymbol n}E[X_1^{n_1}\cdots X_d^{n_d}]$ of the stationary law (their equation (2)), and these moments determine a law on the simplex, the stationary law converges weakly as $\theta \to 0$ to $\sum_a\pi_a\delta_{\boldsymbol e_a}$, the law that puts mass $\pi_a$ on the population fixed for type $a$. For two alleles this is the limit $p_0\,\delta_0 + p_1\,\delta_1$ of the stationary frequency of one type, with weights given by the stationary distribution $\pi$ of the $2 \times 2$ matrix $P$.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](k-allele-wright-fisher-generator.md)

## Expansion

- Prove that the stationary sampling probability $p(\boldsymbol n;\theta)$ equals the probability of the configuration $\boldsymbol n$ at the leaves of a Kingman coalescent tree of $n$ genes whose root type is drawn from $\pi$ and along whose edges mutations occur at rate $\theta/2$, each changing type $i$ to type $j$ with probability $P_{ij}$ (stated without proof in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, the sentence containing equation (2), the paragraph after equation (5), and Theorem 1, first sentence).
- Prove that $E[\mathcal Lf(\boldsymbol X)]=0$ for the diffusion $\boldsymbol X$ in its stationary distribution, for $f$ in the domain of the generator (used without proof in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, the paragraph after equation (3), citing A. Etheridge, *Some mathematical models from population genetics*, 2011, p. 46).
- Prove that the sampling probabilities satisfy the recursion (5) (Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, equations (3)–(5)).
- Prove that $p(\boldsymbol e_i;\theta)=\pi_i$ for each type $i$ (stated without proof in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, the sentence after equation (5)).
- Prove that the probability that a sample of $n$ is monomorphic of type $a$ with no mutation in the coalescent tree is $\pi_a\bigl(1-\theta\sum_{l=1}^{n-1}\frac1l\bigr)+O(\theta^2)$ (Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, proof of Theorem 1, equation (10)).
- Prove that the probability that a sample of $n$ is monomorphic of type $a$ with exactly one mutation, from type $a$ to itself, in the tree is $\theta\pi_aP_{aa}\sum_{l=1}^{n-1}\frac1l+O(\theta^2)$ (Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, proof of Theorem 1, equation (11)).
- Prove that a configuration with exactly two non-zero entries has probability $O(\theta)$ as $\theta\to0$ (Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, Theorem 1, equation (8), and its proof, equation (12)).
- Prove that a configuration with more than two non-zero entries has probability $O(\theta^2)$ as $\theta\to0$ (stated without proof in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, Theorem 1, equation (9)).
- Prove that a probability law on the simplex is determined by its moments $E[X_1^{n_1}\cdots X_d^{n_d}]$ (not covered in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, the paragraph after the proofs of Theorem 1).
- Prove that convergence of all moments $E[X_1^{n_1}\cdots X_d^{n_d}]$ implies weak convergence of laws on the simplex (not covered in Burden and Griffiths, 2018, arXiv:1802.07875v2, Section 2, the paragraph after the proofs of Theorem 1).
4. Not stated in the cited source, a separate target: with genic selection $\sigma$ and two alleles with mutation rates $\theta_1 = \varepsilon\alpha_1$, $\theta_2 = \varepsilon\alpha_2$, the weak limit $p_0\,\delta_0 + p_1\,\delta_1$ of the stationary law as $\varepsilon \to 0$ with $p_1/p_0 = (\alpha_1/\alpha_2)e^{2\sigma}$, and its identification with the stationary law of the two-state substitution chain with rates $\frac{\theta_1}{2}K(\sigma)$ and $\frac{\theta_2}{2}K(-\sigma)$, $K(\sigma) = 2\sigma/(1 - e^{-2\sigma})$.

## Sources

- C. J. Burden and R. C. Griffiths, The stationary distribution of a sample from the Wright–Fisher diffusion model with general small mutation rates, J. Math. Biol. 78 (2019), 1211–1224, Section 2, equations (1), (2) and (7), and Theorem 1 (numbering of arXiv:1802.07875v2; the theorem is numbered 2.1 in another arXiv version). <https://doi.org/10.1007/s00285-018-1306-y>
- C. J. Burden and R. C. Griffiths, arXiv:1802.07875v2 (2018), read; published as J. Math. Biol. 78 (2019), 1211–1224.
