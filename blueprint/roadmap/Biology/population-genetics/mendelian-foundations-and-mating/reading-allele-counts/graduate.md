# Graduate evolutionary genetics: condition on the generation

A notebook records two $A$ copies out of four. The count might be a sample from a fixed pool or the complete state of a small descendant generation. These are different random variables even when their likelihoods agree. This course follows the state forward, its ancestry backward and the observations conditional on the state.

## Entry and objectives

Bring finite Markov chains, conditional expectation, the tower property and elementary stochastic processes. From the [undergraduate route](undergraduate.md), bring the ability to count gene copies, distinguish genotype heterozygosity from $H(p)=2p(1-p)$ and derive the weighted pooling identity. By the end, derive a moment recursion and absorption probability, convert a discrete waiting time to coalescent units, and use an observation law to show what a design cannot identify.

## 1. Fix the present before averaging the future

**Prerequisite:** conditional expectation. Fix $M\ge1$ gene copies at one neutral biallelic locus; $X_t\in\{0,\ldots,M\}$ and $P_t=X_t/M$. Generations do not overlap. There is no mutation or migration. Each descendant copies one independent, uniform parental copy. Given the history through $t$ with $P_t=p$, the [transition row](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher-prob-eq-binomial.md) is $X_{t+1}\sim\mathrm{Bin}(M,p)$. Summing independent indicators and dividing by $M$ gives

$$
\mathbb E[P_{t+1}\mid P_t=p]=p,\qquad
\operatorname{Var}(P_{t+1}\mid P_t=p)=p(1-p)/M.
$$

Thus the frequency is a bounded martingale; it need not stay constant on a realized path. **Check:** at an interior state the conditional variance is positive; at either endpoint it is zero. Read Birkner §1.1 and Coop Appendix A.2, equations A.28–A.29.

## 2. What survives repeated generations?

**Prerequisite:** Unit 1 and iterated expectation. Since $\mathbb E[(P_{t+1})^2\mid P_t=p]=p^2+p(1-p)/M$, [one step](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/sum-prob-mul-heterozygosity.md) multiplies expected $H$ by $1-1/M$. From deterministic $P_0=p$, [iteration](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/sum-mat-pow-mul-heterozygosity.md) gives $\mathbb E[H(P_t)]=(1-1/M)^tH(p)$. This is heterozygosity for *two draws with replacement*. Coop §4.1, equations 4.1–4.2, follows two distinct copies. For fixed $M\ge2$ their chance of differing at the same state is $M H(p)/(M-1)$: a repeated physical copy can never differ from itself. The multiplier is constant across states and generations, so both quantities have the same decay factor.

Both endpoints absorb. To see why an endpoint is reached almost surely, note that every interior state has positive probability of producing only one allele type in the next generation. There are finitely many interior states, so the minimum such probability is positive whenever the interior is nonempty. The chance of avoiding both endpoints for another $t$ generations is therefore bounded by a geometric tail. The bounded martingale converges to 0 or 1; taking expectations gives [fixation probability](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/measure-real-markov-chain-measure-exists.md) $p$. For $M=1$ the initial state is already an endpoint. See Birkner §1.1.

**Remove a hypothesis.** Allow independent mutation $a\to A$ with probability $u>0$ per descendant copy. From $P_t=0$, the chance of seeing at least one $A$ next generation is $1-(1-u)^M>0$: the lower endpoint is no longer absorbing. This changes inheritance, not sampling precision.

## 3. Run the genealogy backward; keep the clock

**Prerequisite:** Unit 1 and geometric waiting times. Start with two *distinct* copies, $M\ge2$. While their lineages remain distinct, independent uniform parental choices coincide with probability $1/M$ each generation. For the first common-parent time $T$ counted in generations, $\Pr(T>g)=(1-1/M)^g$ for integers $g\ge0$ and $\mathbb E[T]=M$. Sum the survival probabilities for the mean. A diploid ideal population of $N$ individuals has $M=2N$ copies; substituting $N$ for $M$ halves the time scale.

For fixed $s\ge0$ and a fixed pair, take $g=\lfloor Ms\rfloor$ and let the constant size $M$ grow. Then $\Pr(T/M>s)\to e^{-s}$. One unit of $s$ is $M$ generations: rate one is *per scaled unit*, not per generation. Take logs, using $M\log(1-1/M)\to-1$. The [fixed-lineage limit](../../../coalescent-theory/kingman-s-coalescent-and-watterson-s-estimator/tendsto-no-coal-prob-pow-floor.md) also treats the first collision of $k$ lineages. This is a waiting-time limit, not a proof of convergence of the whole frequency process. See [coalescent theory](../../../coalescent-theory/README.md), Coop §4.2, equations 4.21–4.22, and Birkner §1.1, equation 1.1.

**Check the approximation.** At $M=4,g=4$ the exact survival probability is $81/256$, not $e^{-1}$. Replacing a finite generation step by a continuous clock changes the answer even in a neutral population.

## 4. Subdivision: which parameters are visible?

**Prerequisite:** Unit 1 and the undergraduate mixture. Fix group frequencies $p_j$ and weights $w_j\ge0$ summing to one. For *each* observed copy independently choose its group using $w$ and then its allele using that group's frequency. Discard group labels. The count in $n\ge1$ draws has law $\mathrm{Bin}(n,\bar p)$, where $\bar p=\sum_jw_jp_j$: marginalize one indicator and use independence across draws. Its law identifies $\bar p$ through its mean, but one realized count does not determine $\bar p$ exactly.

**Counterexample to identification.** With equal weights, frequencies $(1/5,4/5)$ and $(1/2,1/2)$ give the same count law at every $n$ under this design, but different within-group heterozygosities. Neither the subdivision nor a population size or migration rate can be recovered from that law alone. Keeping unordered genotypes within sites, or keeping separate counts and denominators by group, changes the observation. Fixing a quota from each group is also a different design: with one copy from each of two groups fixed for opposite alleles, the total is always one, not $\mathrm{Bin}(2,1/2)$. Read Coop §§2.1, 3.0.1 and 6.2 for the distinction between frequencies and a demographic model.

## 5. Worked capstone: follow four copies, then observe them

**Prerequisite:** Units 1–4. For $M=4$ start with two $A$ copies, so $p=1/2$. In order $j=0,1,2,3,4$, the next-count probabilities are $(1,4,6,4,1)/16$. Let $P'=j/4$ in outcome $j$. The row is symmetric around $1/2$. Summing $P'^2$ against the row gives $5/16$, so

$$
\mathbb E[P']=1/2,\qquad \operatorname{Var}(P')=5/16-1/4=1/16,
\qquad \mathbb E[2P'(1-P')]=2(1/2-5/16)=3/8.
$$

For arbitrary $M$ the expected loss in one generation is $H(p)/M$; here it is $1/8$. In the [two-meadow example](undergraduate.md) the gap is $9/50$ between two pairing schemes *at one time*. Drift still gives $1/8$ when all parents come from a single pool; the pooling gap is then zero.

Finally observe four independent copies **with replacement** from the new generation, without changing it. Given $P'$, the observed frequency has mean $P'$ and variance $P'(1-P')/4$. The [two-stage variance](observation-after-drift.md) is therefore $1/16+3/64=7/64$. An observer who takes a census instead sees $P'$ exactly. State which variance increasing the number of observations can remove; it cannot remove the $1/16$ accumulated during reproduction.

## Frontier and reading

**Frontier exercise, not an open theorem.** Compose the transition row for $M=2N$ gene copies in a diploid population with the observation row for $n$ draws, for all positive integers $N,n$ and every initial count, including endpoints. The [finite-sum argument](observation-after-drift.md) shows exactly what a formal proof must certify: the $M$ term is variation in the population; the $n$ term remains only because of how that population was observed. More allele counts would not prove the identity, and the identity would not show that any particular population obeys the model. See Coop (August 2020), §4.1 and Appendix A.2.

- [Graham Coop, *Population and Quantitative Genetics*](https://www.zoology.ubc.ca/~whitlock/bio434/popgen_notes.pdf), August 2020, chapters 2–4, §6.2 and Appendix A.2.
- [Matthias Birkner, *Stochastic models from population biology*](https://www.staff.uni-mainz.de/birkner/lehre_archiv/smpb-30.6.05.pdf), TU Berlin, June 2005, §1.1, pp. 1–2.
- [Illinois ANSC 446 / IB 416](https://courses.illinois.edu/schedule/2021/spring/ANSC/446) includes drift, subdivision and coalescence at both upper-division and graduate levels. [Harvard's BIG track](https://dbmi.hms.harvard.edu/education/phd-program/big-phd-track) supplies graduate curriculum context for combining genetics, statistics and population studies, not the source of the formulas.
