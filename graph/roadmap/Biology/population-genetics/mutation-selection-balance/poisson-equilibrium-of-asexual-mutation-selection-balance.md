# Poisson equilibrium of multiplicative mutation–selection balance in an asexual population

Consider an infinite, strictly asexual population of haploid individuals with discrete, non-overlapping
generations, in which an individual carrying $k$ deleterious mutations has fitness $(1 - s)^k$, where $0 < s < 1$,
and contributes to the next generation in proportion to its fitness. After selection, each individual acquires a
number of new deleterious mutations that has the
[Poisson law](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md) with mean
$U > 0$, independently of its fitness, and mutations are never lost. Take the census after mutation and before
selection, and let $K$ be the number of mutations carried by an individual chosen at random. Then the Poisson law
with mean $U/s$ is an equilibrium: if $K$ has the Poisson law with mean $U/s$ in one generation, it has the same
law in the next. At this equilibrium the mean fitness is

$$\bar w = \mathbb E\bigl[(1 - s)^K\bigr] = e^{-U},$$

which does not depend on $s$, and the mutation-free class has frequency $\mathbb P(K = 0) = e^{-U/s}$.

## Expansion

Statement prerequisites:

- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

Proof prerequisites:

- [Finite sums of independent Poisson variables are Poisson](../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/poisson-distribution/has-law-sum-poisson-measure.md)

## Remarks

Johnson's population reproduces only asexually and is so large as to be effectively infinite; generations are discrete
and do not overlap, and the life cycle has two events only, mutation and selection, so that their order is
immaterial; he counts the population after mutation and before selection, lets the mutations that each individual
gains in a generation be Poisson-distributed, the mean being $U$ for the wild-type subpopulation, and makes the
mutation rate independent of an individual's fitness; and, the number of loci being in effect infinite, each
deleterious allele stays vanishingly rare, so that neither back-mutation nor recurrent mutation occurs (p. 2390).
For selection, each individual's share of offspring is proportional to its fitness (p. 2391). He notes that a given
mutation here reduces fitness by a factor $e^{-s}$ rather than exactly $(1 - s)$ (p. 2390), and calls $\bar s$ the
average drop in log fitness per mutation (p. 2389): in Johnson's usage, $s$ is the effect of a mutation on
log-fitness and $\bar s$ its mean, not the $s$ of the statement. His recursion for mutation, (7), rests, he says, on
the Laplace-transform convolution theorem, by which the distribution of a sum of independent terms has as its LT the
product of the terms' LTs (p. 2391). Since an equilibrium distribution of fitness exists
whatever the highest fitness found in the population, he assumes, as he may, that a genotype of fitness $w = 1$, the
fittest, is present, and gives the mean fitness $e^{-U}$ at equilibrium (p. 2391). When mutational effects fall into
$n$ discrete classes, a fraction $\alpha_i$ of mutations lying in the $i$th class with effect $s_i$ on log-fitness,
he states after his (10) that the class-by-class mutation counts are independent Poisson variables, the $i$th with
mean $\alpha_iU/(1 - e^{-s_i})$, which for a single class reproduces Haigh's (1978) result, $(1 - e^{-s_i})$ being
the classical selection coefficient (p. 2391). For a population that is genetically homogeneous at the start, with
$x = 0$ for every individual at time zero, he gives the dynamics, his (12), and the mean fitness at time $t \ge 3$,
$\langle w\rangle = e^{U(\tilde d(t) - 1)}$, his (14); the limit (16), he notes, obeys the recursion equation (9),
confirming that the long-time limit of the dynamics coincides with the equilibrium computed directly (Section
3(a)(ii), pp. 2391–2392). When every mutation raises $x$ by the same amount $\bar s$, $\tilde d(z) = e^{-\bar sz}$
(Section 4(a), p. 2393).

Gordo and Charlesworth (p. 1379): an asexual population of effectively infinite size that keeps receiving
deleterious mutations reaches an equilibrium in which the constant arrival of new mutations is countered by
selection, a deterministic balance between mutation and selection; if every mutation acts independently with the
same effect, then, in a haploid population mating at random, at equilibrium the mutation count of an individual
follows a Poisson law with mean $u/s$ (Kimura and Maruyama 1966; Haigh 1978), with $u$ the mutation rate per genome
and $s$ the selection coefficient acting against each deleterious mutation; at that deterministic equilibrium,
$n_0 = N\exp(-u/s)$ of the $N$ breeding adults of a large population are mutation-free (the best or least-loaded
class); and after the loss of the best class, the class with one mutation takes over as least-loaded. Their starting
point (p. 1380) is mutation-selection balance in an asexual haploid population, with $x_0 = \exp(-u/s)$ for the
least-loaded class's frequency, an equilibrium that exists only if the best class has more than one individual
($n_0 = Nx_0 > 1$); should the least-loaded class die out by chance ($x = 0$), the ratchet clicks, and the mean
fitness drops towards $(1 - s)e^{-u}$, its value at the next deterministic equilibrium.

For asexual reproduction with a Poisson count of new mutations of mean $2M$, Kimura and Maruyama find that at an
equilibrium leaving unchanged the frequency $f_0$ of individuals without mutant genes, the mean fitness is
$\bar w = w_0e^{-2M}$, their (3.3), their (3.1) being fully general, with no restriction on the form of the $w_i$;
if mutations are taken to be harmful, with the mutation-free individuals fittest, the mutational load is
$1 - e^{-2M}$, their (3.4) (p. 1343). Johnson cites this (p. 2389): when mutations arrive in each generation as a
Poisson process of rate $U$, the population's mean fitness is $e^{-U}$, whatever the mutational effects'
distribution and size and however much epistasis there is (Kimura & Maruyama 1966). Felsenstein writes that working
out how mutations affect mean population fitness yields a general result, rather unexpected, the so-called
Haldane-Muller principle: mutation lowers mean fitness by exactly the rate at which the deleterious allele arises by
mutation (p. 156). He derives it at one locus, (III-28)–(III-33), and notes that if population mean fitness
factorizes over loci into their separate mean fitnesses, as happens when fitnesses multiply across loci without
linkage disequilibrium, $n$ partially dominant loci give $\bar w \simeq (1 - 2u)^n \simeq e^{-2nu}$, (III-34)
(Section III.7, p. 157).

## Sources

- T. Johnson, "The approach to mutation–selection balance in an infinite asexual population, and the evolution of mutation rates", *Proc. R. Soc. Lond. B* 266 (1999), 2389–2397, <https://doi.org/10.1098/rspb.1999.0936>: Section 1, p. 2389 (the equilibrium mean fitness $e^{-U}$, after Kimura and Maruyama, and the mean effect $\bar s$); Section 2(a)–(c), pp. 2390–2391 (the model, and the recursions (4)–(7) for selection and mutation); Section 3(a), p. 2391, (8), and Section 3(a)(i), p. 2391, (9) and (10) (the equilibrium, and the comparison with Haigh (1978)); Section 3(a)(ii), pp. 2391–2392 (the approach to equilibrium from a genetically homogeneous population, (11)–(16)); Section 4(a), p. 2393 (mutations of equal effect).
- I. Gordo and B. Charlesworth, "The degeneration of asexual haploid populations and the speed of Muller's ratchet", *Genetics* 154 (2000), 1379–1387, <https://doi.org/10.1093/genetics/154.3.1379>: introduction, p. 1379; "Approximation based on the diffusion equation", p. 1380 (the least-loaded class, and the new equilibrium mean fitness $(1 - s)e^{-u}$ after it is lost).
- M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness", *Genetics* 54 (1966), 1337–1351, <https://doi.org/10.1093/genetics/54.6.1337>: Section 3 "Asexual reproduction", p. 1343, (3.1)–(3.4).
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section III.7 "Mutational Load", pp. 156–157, (III-28)–(III-34).
