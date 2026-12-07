# Undergraduate evolutionary genetics: count copies before pooling groups

Two meadows have the same number of plants. Across them, half the gene copies carry allele $A$, but fewer than half the plants carry two different alleles. Is the count wrong? This course works backward from the table to the sampling unit and the mating population. No trait measurements are needed or supplied.

## Entry and objectives

Bring Mendelian segregation, discrete probability and binomial counting. By the end, reconstruct an allele count from genotype counts, distinguish observed from expected heterozygosity, and explain why neither a pooled deficit nor a change between samples establishes adaptation. Read the units in order; each uses the distinction made in the previous one.

## 1. Count individuals, pairs and copies

**Prerequisite:** Mendelian genetics. A locus is one inherited position; $A$ and $a$ are alternative labels at that position. For $N>0$ diploid individuals, let the counts of the three unordered genotypes be $x,y,z$, respectively $AA,Aa,aa$, with $x+y+z=N$. Counting both copies gives the sample frequency $\hat p=(2x+y)/(2N)$ and observed heterozygote fraction $H_{\rm obs}=y/N$. This is counting, not a mating assumption. If the table is a census, $\hat p$ is the population frequency.

**Try it.** The tables $(2,0,2)$ and $(0,4,0)$ each contain four $A$ copies among eight; one has no heterozygotes, the other has only heterozygotes. Keeping the allele count has discarded the pairing. Read Coop §2.1.

## 2. Randomly sample; then ask what random mating predicts

**Prerequisite:** Unit 1 and independent trials. At fixed population frequency $p$, a sample of $n\ge1$ independent copies drawn with replacement gives $Y\sim\mathrm{Bin}(n,p)$. Write $Y$ as a sum of indicators. The mean of $Y/n$ is $p$ and its variance is $p(1-p)/n$. The difference $Y/n-p$ is **sampling error**; observing the population has not replaced it. See Coop Appendix A.2, equations A.28–A.29. For example, at $p=1/2$ and $n=4$, the chance of observing no $A$ copies is $1/16$, not the probability that the original population has lost $A$.

Random union of two independent gametes from a common pool with frequency $p$ gives [Hardy–Weinberg proportions](../hardy-weinberg-law/offspring-apply.md): $p^2,2p(1-p),(1-p)^2$. There are two ordered ways to be [heterozygous](../hardy-weinberg-law/offspring-heterozygote.md). Write $H(p)=2p(1-p)$ for this **prediction**, not the table entry $H_{\rm obs}$. A finite random-mating sample need not match its expected proportions exactly.

**Remove a hypothesis.** Drop independent pairing: draw one fair allele and pair it with a copy of itself. Each position still has frequency $1/2$, but the probability of a heterozygote is zero, not $H(1/2)=1/2$. The first table in Unit 1 illustrates this pairing rule. Read Coop §2.1.2.

## 3. Change the population, or only the notebook?

**Prerequisite:** Unit 2 and total probability. Consider three *alternative* one-generation model steps, not three names for sampling error. In each, the starting $A$ frequency is $p$.

- **Mutation:** with only $a\to A$ transitions, of probability $u\in[0,1]$ per $a$ copy, the resulting probability of $A$ is $p+u(1-p)$. Condition on the original label (Coop, equation 11.3, with the alleles renamed).
- **Migration:** if a copy's source is an incoming pool of frequency $r$ with probability $m$ and the resident pool otherwise, the resulting probability is $(1-m)p+mr$, for $m,r\in[0,1]$. Condition on source using total probability (Coop, equation A.12). Coop §6.2 uses $m$ for the chance that an island lineage traces back to the mainland in one generation; the frequency formula here follows by conditioning, rather than being a recursion quoted from that section. At $p=1/5$, both $u=1/10$ in the first model and $m=1/5,r=3/5$ in the second give $7/25$. The frequency alone does not say which changed.
- **Drift:** in the [neutral Wright–Fisher model](../../genetic-drift-and-discrete-models/wright-fisher-markov-chain/wright-fisher.md), every one of $M\ge1$ descendant copies chooses an independent, uniform parent from $M$ copies. If $i$ parents carry $A$, the next count has law $\mathrm{Bin}(M,i/M)$. Here the draw **is the next population**. For $M=4,i=2$ the chance of no $A$ descendants is also $1/16$; unlike the observation in Unit 2, this is a biological loss in the model. Read Coop §4.1.

## 4. Capstone: two meadows, one pooled count

**Prerequisite:** Units 1–3. Imagine an equal-weight mixture of two groups that mate randomly *within* group. Their allele frequencies are $1/5$ and $4/5$. For illustration only, genotype counts in two groups of 25 plants that exactly realize their respective proportions are $(1,8,16)$ and $(16,8,1)$. Calculate before combining the rows: each group has expected heterozygosity $8/25$, so the mean within groups is $8/25$. The combined table is $(17,16,17)$; pooling records does not create new heterozygotes. Its allele frequency is $1/2$. Random mating **across** the combined pool would predict $1/2$, giving the gap $1/2-8/25=9/50$.

For any finite set of groups with $p_j\in[0,1]$, nonnegative weights $w_j$ summing to one and $\bar p=\sum_j w_jp_j$, subtract the two predictions and complete the square:

$$
H(\bar p)-\sum_jw_j H(p_j)
=2\left(\sum_jw_jp_j^2-\bar p^2\right)
=2\sum_j w_j(p_j-\bar p)^2.
$$

This is the [Wahlund identity](../../../population-structure/f-statistics/patterson-s-f-statistics/wahlund.md). Its algebra does not require random mating; interpreting the within-group term as the expected fraction of heterozygous individuals does. The gap vanishes precisely when all positive-weight groups have the same frequency. If a field survey samples the groups unequally, the sample shares need not be the population weights. Read Coop §3.0.1, particularly equation 3.7 for equal group weights.

## Exit and frontier

Before starting the [graduate route](graduate.md), explain what denominator each of $N,2N,n,M$ counts; recover $\hat p$ and $H_{\rm obs}$ from a new table; derive the weighted gap; and tell two stories for a zero count, only one of which is extinction. The graduate route additionally requires Markov chains and conditional expectation.

**Empirical question, not an open theorem.** Would a pooled heterozygote deficit in an observational plant survey persist *within* its recorded sites? Coop (August 2020), §3.0.1, explains why the reference population matters. To address this question one needs already-aggregated genotype counts per site, the sampling design and weights, and uncertainty for the within-site deviations. The invented tables resolve no empirical question. Even a persistent deviation would not, by itself, establish adaptation.

## Reading

The [Illinois ANSC 446 / IB 416 outline](https://courses.illinois.edu/schedule/2021/spring/ANSC/446) puts frequency estimation, mating, drift and subdivision in one course. The [University of Washington FISH 340 syllabus](https://courses.washington.edu/fish340/Syllabus.htm), lectures 6–10 and 14–15, orders Mendelian inheritance before fixation indices, drift and migration. The section and equation numbers above refer to [Graham Coop, *Population and Quantitative Genetics*, August 2020](https://www.zoology.ubc.ca/~whitlock/bio434/popgen_notes.pdf), developed for UC Davis EVE 102 and PBG 200A.
