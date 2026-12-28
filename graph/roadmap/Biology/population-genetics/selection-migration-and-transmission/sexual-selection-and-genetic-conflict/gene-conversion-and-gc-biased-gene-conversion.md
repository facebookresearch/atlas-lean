# Allele-frequency change under a specified gene-conversion transmission bias

Let a finite set of alleles have frequencies $p_i\ge0$, $\sum_i p_i=1$.
Use a deterministic diploid, random-mating model with discrete generations,
no mutation, no viability differences and no drift. Homozygotes transmit
their allele. For each heterozygote $ij$, let the probability of transmitting
$i$ be $(1+b_{ij})/2$, where $b_{ii}=0$, $b_{ji}=-b_{ij}$ and
$|b_{ij}|\le1$. Both sexes use this rule. Then the next gamete frequencies are

$$p'_i=p_i^2+\sum_{j\ne i}p_ip_j(1+b_{ij})
       =p_i\left(1+\sum_j b_{ij}p_j\right).$$

They are nonnegative and sum to one. An absent allele remains absent.
For two alleles $A,a$ with $b_{Aa}=b\in[0,1]$, this is
$p'=p+bp(1-p)$. If $b>0$ and $p_0>0$, the deterministic frequency tends to
one by the [meiotic-drive result](../one-locus-selection-dynamics/meiotic-drive-without-viability-differences.md) with $k = (1 + b)/2$.
Here $b$ can be interpreted as the fraction of the gametes that otherwise
would carry $a$ in an $Aa$ heterozygote but carry $A$ after conversion.

This operator differs from two-way mutation, whose increment is
$v(1-p)-up$ for mutation probabilities $u:A\to a$, $v:a\to A$.
Mutation can introduce an absent allele. It also differs from haploid
viability selection with fitnesses $1+s,1$ ($s>0$), whose increment is
$sp(1-p)/(1+sp)$. Similar weak-effect approximations do not identify these
mechanisms or their life cycles.

No exception-free multiallelic extinction conclusion follows from bias in
every pair. For three alleles, take
$b_{12}=b_{23}=b_{31}=1/2$ and the opposite entries $-1/2$.
Every pair is biased, but $p=(1/3,1/3,1/3)$ is fixed, since every row sum is
zero. This is an exact counterexample in the stated deterministic model.

## Depends on

- [Random union of two gametes with the same allele frequencies](../../hardy-weinberg-law/iid-genotype.md)
- [One generation of two-way mutation](../../diffusion-theory/wright-fisher-diffusion-with-mutation/mutated-freq.md)
- [One generation of haploid selection](../../selection-theorems-and-social-evolution/natural-selection-fisher-s-theorem-and-the-price/select.md)

## Proof depends on

- [Probabilities of ordered genotypes under random union](../../hardy-weinberg-law/iid-genotype-apply.md)
- [Averaging transmission probabilities over genotypes](../../../../Probability/distributions/discrete/sampling-in-two-stages-with-probability-mass-fun/binding-a-probability-mass-function-to-a-family.md)
- [Factoring out a common frequency in the recursion and the cyclic example](../../../../Algebra/big-operators/finite-sums-and-products-in-rings/mul-sum.md)
- [Termwise comparison of finite sums for nonnegativity](../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/sum-le-sum.md)
- [Cancellation of antisymmetric pair contributions to the total frequency](../../../../Physics/classical-mechanics/particles-and-oscillations/harmonic-oscillators-equilibrium-and-spring-netw/sum-pairwise-antisymmetric-eq-zero.md)
- [Allele frequency change under meiotic drive without viability differences](../one-locus-selection-dynamics/meiotic-drive-without-viability-differences.md)

## Sources

- T. Nagylaki, "Evolution of a large population under gene conversion", PNAS 80 (1983), 5941–5945, <https://doi.org/10.1073/pnas.80.19.5941>, abstract. It says that analytical and numerical investigation "indicates" its multiallelic conclusions and discusses random perturbations. The explicit reduced transmission model and counterexample above are derived here; the abstract is not treated as an exception-free theorem for all initial states.
- T. Nagylaki, *Evolution of a large population under gene conversion*, PNAS 80 (1983), 5941–5945, [abstract](https://pmc.ncbi.nlm.nih.gov/articles/PMC390193/) (PMC390193.1, first two sentences), for the random-mating and discrete-generation conventions only. The recursion and its consequences, including the cyclic counterexample, are derived here from the stated transmission rule.
