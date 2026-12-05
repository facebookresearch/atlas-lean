# The mean time to monomorphism solves the neutral K-allele backward equation

Let $K \ge 2$ and let $L$ be the [generator of the $K$-allele Wright–Fisher diffusion](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md) without mutation or selection,

$$L = \frac12 \sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_j,$$

with time in units of the population size in gene copies. Let

$$T_i(x) = -2(1 - x_i)\log(1 - x_i), \qquad T(x) = \sum_{i=1}^K T_i(x),$$

which are smooth on the open set $U = \{x \in \mathbb{R}^K : x_i < 1 \text{ for every } i\}$; on the simplex $\Delta_{K-1}$, $U$ leaves out only the vertices $e_1, \dots, e_K$, the states with one allele. Then at every point of $\Delta_{K-1} \cap U$, that is, wherever at least two alleles are present,

$$L T_i = -x_i \quad (i = 1, \dots, K), \qquad L T = -1 .$$

Moreover $T$ extends continuously to the vertices, with $T(e_k) = 0$ for every $k$ (with $0 \log 0 = 0$), and each frequency is $L$-harmonic: $L x_i = 0$.

## Remarks

For $K = 2$, $T(x, 1 - x) = -2\bigl(x\log x + (1 - x)\log(1 - x)\bigr)$ is the [Kimura–Ohta mean absorption time](mean-absorption-time.md), and $LT = -1$ is the [two-allele backward equation it solves](generator-mean-absorption-time.md). The equation identifies $T$ as the [mean time to monomorphism](k-allele-mean-time-to-monomorphism.md).

## Comparison with the source

Ferretti and Ribeca work in generations, in a population of $N$ gene copies, with $S_{C,i} = -N(1 - f_i)\ln(1 - f_i) = \frac N2 T_i$ and $S_C = \sum_i S_{C,i}$. Their Eq. (7) computes the expected change of the entropy $S$ in one generation by a second-order expansion with the moments of the diffusion approximation, $\mathbb{E}[\Delta f_i] = 0$ and $\mathbb{E}[\Delta f_i\,\Delta f_j] = (f_i\delta_{ij} - f_if_j)/N$ (Eq. (6)); for $S_{C,i}$ and $S_C$ they state the results, $\mathbb{E}[\Delta S_{C,i}] = -f_i\,\delta_{[0 < f_i < 1]}/2$ (Eq. (13)) and $\mathbb{E}[\Delta S_C] = -\delta_{[A(t) > 1]}/2$, with $A(t)$ the number of segregating alleles (Eq. (14)), without the computation. With these moments, the second-order expansion of a function $\varphi$ of the frequencies is $\frac12\sum_{i,j}\partial_i\partial_j\varphi\,\mathbb{E}[\Delta f_i\,\Delta f_j] = \frac1N L\varphi$, so Eqs. (13) and (14) are $LT_i = -x_i$ and $LT = -1$ above, in the time unit of $N$ generations.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md)

## Sources

- L. Ferretti and P. Ribeca, "Allelic entropy and times until loss or fixation of neutral polymorphisms", *Genes* 14 (2023), 1751, <https://doi.org/10.3390/genes14091751>: Section 2.1, Eqs. (6), (7) and (13) (p. 3) and Eq. (14) (p. 4); the two-allele case is Eq. (23) (p. 5).
