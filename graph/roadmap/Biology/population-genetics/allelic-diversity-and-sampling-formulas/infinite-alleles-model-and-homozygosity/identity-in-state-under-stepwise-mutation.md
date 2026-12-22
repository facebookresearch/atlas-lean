# Identity in state of two genes under the stepwise mutation model

Let $\theta > 0$. In the stepwise mutation model the allelic states are the integers, and each
mutation changes the state of a gene by $+1$ or by $-1$. Take two genes whose coalescence time
$T$ has the exponential law with rate $1$, as for
[a pair of genes in the Kingman genealogy](../../../coalescent-theory/site-frequency-spectrum/pairwise-differences-under-poisson-mutation/has-law-pair-coal-time-kingman-genealogy.md).
Given $T$, let the numbers $K_1, K_2$ of mutations on the two lineages that join the genes to
their common ancestor be independent Poisson variables with mean $\theta T / 2$ each, and let
the steps of these mutations be independent of each other and of $(T, K_1, K_2)$, each equal to
$+1$ or $-1$ with probability $\tfrac12$. The state of gene $i$ is $X_i = a + S_i$, where $a$ is
the state of the common ancestor and $S_i$ is the sum of the $K_i$ steps on lineage $i$. Then the
two genes are in the same state with probability

$$\mathbb P(X_1 = X_2) = \frac{1}{\pi} \int_0^\pi \frac{d\omega}{1 + \theta (1 - \cos\omega)} = \frac{1}{\sqrt{1 + 2\theta}}.$$

## Depends on

- [Coalescence time of a pair in the Kingman genealogy is Exp(1)](../../../coalescent-theory/site-frequency-spectrum/pairwise-differences-under-poisson-mutation/has-law-pair-coal-time-kingman-genealogy.md)

## Proof depends on

- [Integral of $1/(a + b\cos\theta)$ over a period](../../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/integral-one-div-add-mul-cos-eq.md)
- [Lintegral exp neg mul erlang](../../../../Probability/branching-processes/feller-branching-diffusion/lintegral-exp-neg-mul-erlang.md)

## Remarks

For a population of $N$ diploid individuals in which each gene mutates at rate $u$ per
generation, $\theta = 4Nu$: each lineage then carries mutations at rate $\theta / 2$ per unit of
$2N$ generations. Ohta and Kimura obtained the same value, $1/\sqrt{1 + 8N_e v}$ with
$\theta = 4N_e v$ for effective size $N_e$ and mutation rate $v$, as the equilibrium expected
homozygosity $\sum_i x_i^2$ of the allele frequencies $x_i$ in the diffusion approximation.

Ohta and Kimura compare the effective number of alleles $\sqrt{1 + 8N_e v}$ with the value
$1 + 4N_e v$ of Kimura and Crow for the infinite-alleles model, in their (9), (10) and Fig. 2: the
two differ little when $4N_e v$ is small, and the stepwise value is much smaller when $4N_e v$ is
large (Summary and p. 204). In their model a step in the positive direction and one in the
negative direction cancel, leading the allele back to its original state (p. 202).

## Proof sketch

The sketch follows the coalescent derivation of Kimmel et al. (Appendix, with (6)–(8) and (12));
the evaluation of the integral in its last step is the page's own, as they state (13) without it.
Since the steps are symmetric, $S_1 - S_2$ given $T$ is the sum of a Poisson number, with mean
$\theta T$, of independent steps $\pm 1$, so for $|s| = 1$ its probability generating function is
$\mathbb E[s^{X_1 - X_2} \mid T] = \exp(-\theta T (1 - \psi(s)))$ with $\psi(s) = (s + s^{-1})/2$.
On the unit circle $u = \theta(1 - \psi(s))$ is real and nonnegative, so averaging over $T$ with
the Laplace transform of the Erlang law with $k = 1$, the exponential law with rate $1$, gives
$R(s) = \mathbb E[s^{X_1 - X_2}] = 1/(1 + \theta(1 - \psi(s)))$.
The probability that $X_1 = X_2$ is the constant term of the Laurent series of $R$, that is,
$(2\pi i)^{-1} \oint R(s)\, s^{-1}\, ds$ over the unit circle; with $s = e^{i\omega}$ and the
symmetry of the integrand under $\omega \mapsto -\omega$ it is the integral displayed above. The
integral of $1/(a + b\cos\omega)$ over a period with $a = 1 + \theta$ and $b = -\theta$, so that
$a > |b|$, equals $2\pi/\sqrt{(1 + \theta)^2 - \theta^2} = 2\pi/\sqrt{1 + 2\theta}$, and the
integral over $[0, \pi]$ is half of it.

## Comparison with the sources

Kimmel et al. work in the time-continuous Moran model with $2N$ haploid individuals, in which
each individual mutates at rate $v$ by a step $U$ with probability generating function
$\varphi$, and their Appendix gives the coalescence time of two lineages the hazard rate
$1/(2N)$; the difference of two allele sizes depends on $U$ only through
$\psi(s) = (\varphi(s) + \varphi(1/s))/2$, which is $(s + s^{-1})/2$ in the single-step case.
As derived here, measuring time in units of $2N$ and writing $\theta = 4Nv$ turns their
equilibrium generating function $R(s, \infty, N) = [2Na(s)]^{-1}$, with
$a(s) = 1/(2N) + 2v[1 - \psi(s)]$, the limit of (7) that their (9) uses, into $R$ above, and their
(12) at constant size and (13) into the displayed identity.

Ohta and Kimura derive the moment equations (4) and (5) for $C_k = E\{\sum_i x_i x_{i+k}\}$ in
the diffusion approximation and take the equilibrium solution that vanishes as $k \to \infty$,
(6)–(8); their check of it, by iterating a finite circle of states numerically and by Monte Carlo
experiments, is numerical.

## Expansion

Derived here; no cited source states the following.

- For $\theta > 0$ the probability exceeds $1/(1 + \theta)$, the homozygosity of the
  infinite-alleles model in the same scaling (the [Kimura–Crow limit](tendsto-eq-homozygosity.md)),
  since $(1 + \theta)^2 = 1 + 2\theta + \theta^2 > 1 + 2\theta$.
- The Appendix of Kimmel et al. prints the conditional generating function
  $R^*(s, 0 \mid T = \tau^*)$ as $e^{2v\tau^*[1 - \psi(s)]}$, while their (6)–(8) require the
  exponent $-2v\tau^*[1 - \psi(s)]$.

## Sources

- T. Ohta and M. Kimura, "A model of mutation appropriate to estimate the number of electrophoretically detectable alleles in a finite population", *Genet. Res.* 22 (1973), 201–204, <https://doi.org/10.1017/S0016672300012994>: pp. 201–202 and Fig. 1, the stepwise model, with steps $+1$ and $-1$ each at rate $v/2$; (4)–(8), pp. 202–203, the equilibrium homozygosity $H_0 = 1/\sqrt{1 + 8N_e v}$, (7); (9), (10) and Fig. 2, pp. 203–204, and the Summary, p. 201, the comparison with the formula of Kimura and Crow; p. 202, the cancellation of opposite steps.
- M. Kimmel, R. Chakraborty, J. P. King, M. Bamshad, W. S. Watkins and L. B. Jorde, "Signatures of population expansion in microsatellite repeat data", *Genetics* 148 (1998), 1921–1930, <https://doi.org/10.1093/genetics/148.4.1921>: pp. 1922–1923, the model (assumptions 1 and 2) and the homozygosity as the probability that two allele sizes are equal, (4); p. 1923, the generating function of the difference of two allele sizes, (6)–(9), the single-step case, and the homozygosity, (12) and (13), $P_0(\infty) = (1 + 8Nv)^{-1/2} = (1 + 2\theta)^{-1/2}$; Appendix, p. 1930, the coalescent representation.
