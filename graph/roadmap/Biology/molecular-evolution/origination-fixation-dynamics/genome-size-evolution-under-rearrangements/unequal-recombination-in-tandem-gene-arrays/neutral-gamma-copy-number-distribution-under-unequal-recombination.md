# Neutral copy-number distribution under unequal recombination

**Model.** In an infinite population, each chromosome carries $y' \ge 1$ tandem copies of a gene; $p_t(y')$ is the frequency of chromosomes with $y'$ copies. Each generation a pair of chromosomes with $y'_m$, $y'_p$ copies is drawn (by fitness; at random under neutrality). With probability $1 - r$ one parental chromosome is transmitted unchanged; with probability $r$ unequal recombination marks a uniformly random copy on each and fuses the head of one with the tail of the other, so the offspring copy number is

$$Y' = B_1 + B_2 - 1, \qquad B_1 \sim \mathrm{Unif}\{1,\dots,y'_m\},\ B_2 \sim \mathrm{Unif}\{1,\dots,y'_p\},$$

with $B_1$ and $B_2$ independent, a trapezoidal law $T(\,\cdot\,; y'_m, y'_p)$ on $\{1, \dots, y'_m + y'_p - 1\}$. The initial frequencies $p_0$ form a probability mass function supported on the positive integers with finite mean $E$. Under neutrality

$$p_{t+1}(y') = (1 - r)\,p_t(y') + r\sum_{y'_1, y'_2} p_t(y'_1)p_t(y'_2)\,T(y'; y'_1, y'_2).$$

**Theorem.** Under neutrality:

1. The recombination kernel for parents with $m,n\ge1$ sums to $1$ and has mean $(m+n)/2$. For $0\le r\le1$, every iterate from $p_0$ remains a probability mass function on the positive integers with mean $E$.
2. For every $a>0$, put $B(a)=(e^a-1)^2/e^a$ and $p_a(y')=B(a)y'e^{-ay'}$ for $y'\ge1$, with $p_a(0)=0$. This is a probability mass function with mean $\coth(a/2)$, and the recursion fixes it for every real $r$ (in particular, every recombination probability).
3. For every $E>1$ there is exactly one $a>0$ with $\coth(a/2)=E$, and that $a$ satisfies $2/E<a<2E/(E^2-1)$.
4. For two independent chromosomes with law $p_a$ ($a>0$), their combined copy number has mass $B(a)^2(y^3-y)e^{-ay}/6$ at $y\ge2$ and zero mass at $0$ and $1$. The convolution identity holds for every real $a$ if $p_a$ denotes the same kernel rather than a probability law.

## Expansion

Stationarity does not depend on $r$ because the recombination step must map $p_a$ to itself; splitting the convolution with the trapezoidal kernel into the regions where $y'$ lies below, between or above $y'_1 \wedge y'_2$ and $y'_1 \vee y'_2$ and summing the geometric series gives back $y' e^{-a y'}$ times the normalizing constant. The mean of $y' e^{-a y'}$ is $(1 + e^{-a})/(1 - e^{-a}) = \coth(a/2)$. Otto et al.'s Proposition 1 uses $a = 2/E[Y']$; this is the leading large-mean approximation to the exact relation $\coth(a/2) = E[Y']$, since $\coth(a/2) = 2/a + O(a)$ as $a \to 0$. The neutral result makes no general prediction about the mean or variance under selection. Fitting the Gamma approximation to human copy-number data for tandemly arrayed genes gives estimates of recombination and selection.

## Sources

- M. Otto, Y. Zheng, T. Wiehe, "Recombination, selection, and the evolution of tandem gene arrays", Genetics 221(3) (2022) iyac052, <https://doi.org/10.1093/genetics/iyac052>, PMCID: PMC9252282: Methods, "Model"; Results, "$y$-only model" (equation (4), Proposition 1, equation (5) and the diploid display that follows it); Appendix, proof of Proposition 1. The exact mean, bounds and diploid convolution above are from `neutral_copyNumber_distribution`; the paper's Eq. (5) uses the rate $2/E_{Y'}$, and its diploid display prints the rate $1/E_Y$.
- `Domains.Biology.PopulationGenetics.UnequalRecombinationCopyNumber.neutral_copyNumber_distribution`, <https://github.com/facebookresearch/atlas-lean/blob/42bcbae4f780c6d17b59e8d0525bceea17381abc/Domains/Biology/PopulationGenetics/UnequalRecombinationCopyNumber.lean#L442-L455>.
