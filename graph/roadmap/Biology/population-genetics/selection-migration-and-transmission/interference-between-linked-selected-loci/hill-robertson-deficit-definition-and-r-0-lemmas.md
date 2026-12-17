# Zero-recombination fixation exclusivity for alleles in repulsion

In the [finite haploid chain](two-locus-finite-wright-fisher-with-selection-an.md)
with $r=0$ and no mutation, any initially absent haplotype remains absent
almost surely for all time. In particular, if $AB$ is initially absent,

$$\mathbb P_0(A\text{ fixes and }B\text{ fixes})=0.$$

For precision distinguish two benchmark conventions.
If $P_A(r),P_B(r)$ are the **marginal fixation probabilities in this same
chain**, define
$\Delta_{\rm marg}(r)=\mathbb P_r(A\text{ and }B\text{ fix})-P_A(r)P_B(r)$.
Then $\Delta_{\rm marg}(0)=-P_A(0)P_B(0)<0$ when both marginals are positive.
If instead $a,b$ are specified fixation probabilities in **isolated
single-locus reference models**, define
$\Delta_{\rm ref}(r)=\mathbb P_r(A\text{ and }B\text{ fix})-ab$.
Then $\Delta_{\rm ref}(0)=-ab<0$ whenever $a,b>0$.
These definitions are not interchangeable for an arbitrary fitness array.

## Depends on

- [Finite two-locus haploid chain](two-locus-finite-wright-fisher-with-selection-an.md)

## Background

- [Broader Hill–Robertson scope](hill-robertson-interference.md)

## Expansion

Use the support lemma at $r=0$: a zero count gives zero probability in the offspring sampling law, so the haplotype is absent in the next generation almost surely. Induction and a countable intersection give persistent absence simultaneously at every generation.

Fixation of an allele is absorbing: once every individual carries it, both haplotypes carrying the alternative allele are absent and cannot return. If $A$ and $B$ both fix, every individual is therefore $AB$ at the later of their first fixation times, contradicting the persistent absence of $AB$.

If $Ab$ and $aB$ both start with positive counts, positive fitness gives each a positive offspring sampling probability. For either haplotype the event that all $M$ offspring copy it in the first generation has positive probability and immediately fixes its corresponding allele. This gives positivity of both same-chain marginal fixation probabilities.

For the neutral chain with $M=4$ and initial counts $(0,1,1,2)$ in the order $(AB,Ab,aB,ab)$, compute $P_A(0)=P_B(0)=1/4$ and $\Delta_{\rm marg}(0)=-1/16$. Separately, take each isolated reference to be a neutral single-locus Wright–Fisher chain of size four started with one copy of the tracked allele. Then $a=b=1/4$ and $\Delta_{\rm ref}(0)=-1/16$. This agreement does not identify the two benchmarks for a general fitness array; isolated reference probabilities must be specified separately.

Exclusivity requires no fitness advantage and therefore also applies when an independently specified selection model makes both alleles beneficial. It addresses only the zero-recombination case of the broader Hill–Robertson objective. Dependence on $r>0$, the quantitative Hill–Robertson effect, and other benchmark comparisons remain separate objectives.

## Proof depends on

- [Haplotype support can only shrink at zero recombination](persistent-absence-at-zero-recombination.md)

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VIII.8 (Muller's ratchet and the Fisher–Muller argument: without recombination, haplotypes that are absent cannot be produced).
