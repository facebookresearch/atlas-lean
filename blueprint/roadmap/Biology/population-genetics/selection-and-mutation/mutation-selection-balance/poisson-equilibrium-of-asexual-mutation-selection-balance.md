# Poisson equilibrium of multiplicative mutation–selection balance in an asexual population

Consider an infinite, strictly asexual population of haploid individuals with discrete, non-overlapping
generations, in which an individual carrying $k$ deleterious mutations has fitness $(1 - s)^k$, where $0 < s < 1$,
and contributes to the next generation in proportion to its fitness. After selection, each individual acquires a
number of new deleterious mutations that has the
[Poisson law](../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md) with mean
$U > 0$, independently of its fitness, and mutations are never lost. Take the census after mutation and before
selection, and let $K$ be the number of mutations carried by an individual chosen at random. Then the Poisson law
with mean $U/s$ is an equilibrium: if $K$ has the Poisson law with mean $U/s$ in one generation, it has the same
law in the next. At this equilibrium the mean fitness is

$$\bar w = \mathbb E\bigl[(1 - s)^K\bigr] = e^{-U},$$

which does not depend on $s$, and the mutation-free class has frequency $\mathbb P(K = 0) = e^{-U/s}$.

## Expansion

Statement prerequisites:

- [Poisson law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

Proof prerequisites:

- [Finite sums of independent Poisson variables are Poisson](../../../../Probability/distributions/discrete/poisson-distribution/has-law-sum-poisson-measure.md)

## Remarks

Johnson writes: "I assume that there is an effectively infinite, strictly asexual population"; "Generations are
assumed to be discrete and non-overlapping. There are only two events in the life cycle, selection and mutation, so
the ordering does not matter. It is more convenient to choose the census point to be after mutation but before
selection. The number of mutations arising per individual, per generation, is a Poisson variate with some mean ($U$
in the wild-type subpopulation). The mutation rate is assumed to be independent of the fitness of an individual";
and "the number of loci is effectively infinite, so that the frequencies of deleterious alleles are vanishingly
small, and therefore there is no back-mutation or recurrent mutation" (p. 2390). Of selection he writes: "Each
individual contributes to the next generation in proportion to its fitness" (p. 2391). He notes that "here a given
mutation does not reduce fitness by a factor exactly $(1 - s)$, but by a factor $e^{-s}$" (p. 2390), and calls
$\bar s$ "the mean reduction in log fitness caused by each mutation" (p. 2389): in the quotations from Johnson, $s$
is the effect of a mutation on log-fitness and $\bar s$ its mean, not the $s$ of the statement. Of his recursion for
mutation, (7), he writes: "This simple expression is obtained by making use of the convolution theorem for Laplace
transforms, i.e. the LT of the distribution of the sum of independent random variables is the product of their
individual LTs" (p. 2391). He writes: "Equilibrium fitness distributions exist for any chosen maximum fitness
present in the population, so without loss of generality suppose that the fittest genotype, with fitness $w = 1$, is
present in the population", and gives the mean fitness $e^{-U}$ at equilibrium (p. 2391). For "a distribution of
effects composed of $n$ discrete classes, with a fraction $\alpha_i$ being in the $i$th class and having effect
$s_i$ on log-fitness", he writes, after his (10): "the numbers of mutations in different classes are independently
Poisson distributed, with the mean for the $i$th class being $\alpha_iU/(1 - e^{-s_i})$. For a single class of
mutation, this is identical to Haigh's (1978) result, because $(1 - e^{-s_i})$ is the selection coefficient in the
classical sense" (p. 2391). For a population "which is initially genetically homogenous", with $x = 0$ for all
individuals at time zero, he gives the dynamics, his (12), and the mean fitness at time $t \ge 3$,
$\langle w\rangle = e^{U(\tilde d(t) - 1)}$, his (14); of the limit (16) he writes: "This satisfies the recursion
equation (9), which verifies that finding the limiting state of the dynamics as $t \to \infty$ gives the same result
as finding the equilibrium directly" (Section 3(a)(ii), pp. 2391–2392). "If all mutations have an equal effect of
increasing $x$ by some amount $\bar s$, then $\tilde d(z) = e^{-\bar sz}$" (Section 4(a), p. 2393).

Gordo and Charlesworth write: "An effectively infinite asexual population subject to recurrent deleterious mutations
will achieve an equilibrium resulting from the continuous appearance of new mutations opposed by selection against
them: deterministic mutation-selection balance. With independent and identical effects of each mutation, the
equilibrium number of mutations in a haploid randomly mating population follows a Poisson distribution with mean
$u/s$ (Kimura and Maruyama 1966; Haigh 1978), where $u$ is the per genome mutation rate and $s$ is the selection
coefficient against a deleterious mutation. At this deterministic equilibrium, the number of individuals free of
mutations (the best or 'least-loaded' class) in a large population of $N$ breeding adults, is $n_0 = N\exp(-u/s)$",
and "Once the best class is lost, the new least-loaded class is now the one that has one mutation" (p. 1379). They
write: "We start with a haploid asexual population at equilibrium under mutation-selection balance, with
$x_0 = \exp(-u/s)$ being the frequency of individuals in the least-loaded class. The existence of this equilibrium
requires that the number of individuals in the best class ($n_0 = Nx_0$) be $>1$", and "If by chance the
least-loaded class goes extinct ($x = 0$), then the ratchet has clicked and the mean fitness will decline toward a
new deterministic equilibrium value, $(1 - s)e^{-u}$" (p. 1380).

For asexual reproduction, "If the number of new mutations follows Poisson distribution with mean $2M$", Kimura and
Maruyama find that at an equilibrium at which the frequency $f_0$ of individuals with no mutant genes is unchanged
the mean fitness is $\bar w = w_0e^{-2M}$, their (3.3), where their (3.1) "is quite general and no restriction is
given to the form of $w_i$'s"; "if we assume that mutations are deleterious and the individuals with no mutant genes
have the highest fitness", the mutational load is $1 - e^{-2M}$, their (3.4) (p. 1343). Johnson cites this: "if
mutations arise as a Poisson process at rate $U$ per generation, then the population mean fitness is $e^{-U}$,
regardless of the distribution or magnitude of mutational effects, or the degree of epistasis (Kimura & Maruyama
1966)" (p. 2389). Felsenstein writes that computing the effect of mutations on mean population fitness "leads to a
rather surprising general result known as the Haldane-Muller principle", and that "the presence of mutation
depresses the mean fitness of the population by an amount equal to the rate of mutation to the deleterious allele"
(p. 156). He derives it at one locus, (III-28)–(III-33), and writes: "If population mean fitness is the product of
mean fitnesses for the individual loci, as will be the case if there is multiplication of fitnesses between loci and
no linkage disequilibrium, then for $n$ partially dominant loci $\bar w \simeq (1 - 2u)^n \simeq e^{-2nu}$",
(III-34) (Section III.7, p. 157).

## Sources

- T. Johnson, "The approach to mutation–selection balance in an infinite asexual population, and the evolution of mutation rates", *Proc. R. Soc. Lond. B* 266 (1999), 2389–2397, <https://doi.org/10.1098/rspb.1999.0936>: Section 1, p. 2389 (the equilibrium mean fitness $e^{-U}$, after Kimura and Maruyama, and the mean effect $\bar s$); Section 2(a)–(c), pp. 2390–2391 (the model, and the recursions (4)–(7) for selection and mutation); Section 3(a), p. 2391, (8), and Section 3(a)(i), p. 2391, (9) and (10) (the equilibrium, and the comparison with Haigh (1978)); Section 3(a)(ii), pp. 2391–2392 (the approach to equilibrium from a genetically homogeneous population, (11)–(16)); Section 4(a), p. 2393 (mutations of equal effect).
- I. Gordo and B. Charlesworth, "The degeneration of asexual haploid populations and the speed of Muller's ratchet", *Genetics* 154 (2000), 1379–1387, <https://doi.org/10.1093/genetics/154.3.1379>: introduction, p. 1379; "Approximation based on the diffusion equation", p. 1380 (the least-loaded class, and the new equilibrium mean fitness $(1 - s)e^{-u}$ after it is lost).
- M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness", *Genetics* 54 (1966), 1337–1351, <https://doi.org/10.1093/genetics/54.6.1337>: Section 3 "Asexual reproduction", p. 1343, (3.1)–(3.4).
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section III.7 "Mutational Load", pp. 156–157, (III-28)–(III-34).
