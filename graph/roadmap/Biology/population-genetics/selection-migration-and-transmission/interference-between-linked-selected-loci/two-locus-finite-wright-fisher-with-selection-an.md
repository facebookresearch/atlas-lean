# A finite haploid selection–recombination Wright–Fisher chain

Fix an integer $M\ge1$, positive haplotype fitnesses $w_g$ for
$g\in\{AB,Ab,aB,ab\}$ and $r\in[0,1/2]$.
The state space is the four-part compositions $n$ of $M$, with
$x_g=n_g/M$. First use canonical [haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
to form $y_g=x_gw_g/\sum_hx_hw_h$. Then use canonical
[recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine.md)
to form $p_{ab}=(1-r)y_{ab}+r(\sum_vy_{av})(\sum_uy_{ub})$.
Equivalently $p_g=y_g-e_grD(y)$ with $e=(1,-1,-1,1)$.
Finally draw the next composition $m$ by $M$ independent categorical
trials with probabilities $p$:

$$P(n,m)=\frac{M!}{\prod_gm_g!}\prod_gp_g^{m_g},
\qquad m_g\ge0,\quad\sum_gm_g=M,$$

using $0^0=1$. These are nonnegative numbers summing to one, so this
defines a finite Markov chain. There is no mutation in this model.
With equal fitnesses each single-locus allele-count process, with respect
to the full chain's history, has the canonical
[neutral Wright–Fisher transition kernel](../../wright-fisher-markov-chain/wright-fisher.md).

## Depends on

- [Haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)
- [Random mating with recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine.md)
- [Neutral Wright–Fisher kernel](../../wright-fisher-markov-chain/wright-fisher.md)
- [Linkage disequilibrium $D$ of the four haplotypes](../../linkage-disequilibrium-and-haldane-s-map-functio/linkage-diseq.md)
- [Multinomial law of the next composition](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Markov property with respect to a filtration](../../../../Probability/markov-chains/chapman-kolmogorov-equations/is-markov-chain.md)
- [Finite-state Markov property for the allele counts](../../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)

## Proof depends on

- [Positivity of mean fitness](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/mean-fitness-pos.md)
- [Nonnegativity after haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select-nonneg.md)
- [Normalization after haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/sum-select.md)
- [Nonnegativity after recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine-nonneg.md)
- [Normalization after recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/sum-recombine.md)
- [Recombination in terms of $D$](../../linkage-disequilibrium-and-haldane-s-map-functio/recombine-eq-sub.md)
- [Multinomial law of the histogram of independent draws](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/has-law-fin-histogram.md)
- [Mass of the multinomial law at a count vector](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-apply.md)
- [Factorial formula for a composition of $M$](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real-eq-factorial-div.md)
- [Nonnegativity of the multinomial masses](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real-nonneg.md)
- [Multinomial theorem for the row sum](../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/sum-multinomial-real-eq-pow.md)
- [Construction of a chain with the prescribed law given the full history](../../../../Probability/markov-chains/construction-of-markov-chains/markov-chain-construction.md)
- [Preservation of first-locus frequencies by recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-fst-recombine.md)
- [Preservation of second-locus frequencies by recombination](../../linkage-disequilibrium-and-haldane-s-map-functio/allele-freq-snd-recombine.md)
- [Independence under separate measurable maps of the draws](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Binomial law of a sum of independent, identically distributed Bernoulli variables](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Binomial rows of the neutral Wright–Fisher kernel](../../wright-fisher-markov-chain/wright-fisher-prob-eq-binomial.md)
- [Two-locus haploid Wright–Fisher chain with multiplicative selection](two-locus-haploid-wright-fisher-chain.md) for the comparison when $M=2N$ and the fitnesses factor.

## Expansion

Construct the law from each initial composition for arbitrary $M$ and positive fitnesses,
including odd $M$ and fitnesses that do not factor. Specify each neutral allele-count
transition by its joint probability with every finite history of the four counts, including
histories of probability zero.

## Sources

- J. Felsenstein, "The evolutionary advantage of recombination", Genetics 78 (1974), 737–756, <https://doi.org/10.1093/genetics/78.2.737>.
- ATLAS, `Domains/Biology/PopulationGenetics/Selection.lean` (`meanFitness`, `select`),
  `Linkage.lean` (`recombine`, `linkageDiseq`) and `WrightFisherChain.lean` (`wrightFisher`)
  in the same folder, and `MathlibExt/Probability/Distributions/Multinomial.lean`
  (`ProbabilityTheory.multinomial`), for the selection, recombination, neutral kernel and sampling
  conventions. The general chain and its conditional neutral marginal laws are derived here.
- ATLAS, `Domains/Biology/PopulationGenetics/TwoLocusWrightFisher.lean`
  (`haploidFitness`, `propagules`, `twoLocusHaploidWrightFisherChain`), for the comparison model
  only. The identification for $M=2N$ and $w_{uv}=\alpha_u\beta_v$ with positive factors is derived
  here, with $P_j=A$, $P_k=B$, $r_{jk}=r$,
  $s_j=2(\alpha_A-\alpha_a)/(\alpha_A+\alpha_a)$ and $s_k=2(\beta_B-\beta_b)/(\beta_B+\beta_b)$.
