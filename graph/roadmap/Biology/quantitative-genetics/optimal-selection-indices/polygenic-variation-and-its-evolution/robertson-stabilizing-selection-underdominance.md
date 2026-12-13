# Robertson's theorem that stabilizing selection on an additive trait destabilizes polymorphism

If quadratic stabilizing selection acts on an additive trait whose population mean stays at the optimum, each locus not at frequency one half moves away from one half every generation and polymorphism is lost, as under underdominance.

Let an additive trait $z=aN_j+B+e$ be the sum of the genotypic value at a biallelic locus $j$ ($N_j\in\{0,1,2\}$ copies of allele $A$ at frequency $p_t\in(0,1)$, $q_t=1-p_t$, Hardy–Weinberg proportions, $a\ne0$), a background value $B$ and an environmental deviation $e$, with $N_j$ independent of $(B,e)$; let fitness be $w(z)=1-s(z-\theta)^2$ with $s>0$ small enough that $w>0$ on the support, and assume, as in Robertson's multilocus setting, that the population mean equals $\theta$ in every generation (other loci compensate).

**Theorem (Robertson, 1956).** Under the hypotheses above the marginal allelic fitnesses satisfy $w_A-w_a=-sa^2(q_t-p_t)$, so

$$
p_{t+1}-p_t=\frac{s\,a^2\,p_t\,q_t\,(p_t-q_t)}{\bar w_t},
$$

hence $p_t$ moves monotonically away from $\tfrac12$ and converges to $0$ or $1$ unless $p_0=\tfrac12$. The conclusion depends on the mean staying at the optimum: for a single locus with a fixed optimum the mean shifts with $p_t$ and the interior equilibrium can be stable.

## Depends on

None.

## Proof depends on

- [Fisher's variance decomposition](../../fisher-s-decomposition-of-genetic-variance/gen-var-eq-add-var-add-dom-var.md)
- [House-of-cards approximation for polygenic mutation–selection balance](../../continuum-of-alleles-model-of-mutation-and-stabi/house-of-cards-approximation-to-mutation-selection-balance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quadratic optimum fitness and marginal genotype fitnesses.
2. Underdominance of the induced one-locus fitnesses at the optimum.
3. Instability of polymorphic equilibria and loss of variance.

## Sources

- [A. Robertson, *The effect of selection against extreme deviants based on deviation or on homozygosis*, Journal of Genetics 54 (1956), 236-248](https://doi.org/10.1007/BF02982779)
- [B. Walsh and M. Lynch, Evolution and Selection of Quantitative Traits, Oxford University Press (2018)](https://doi.org/10.1093/oso/9780198830870.001.0001)
