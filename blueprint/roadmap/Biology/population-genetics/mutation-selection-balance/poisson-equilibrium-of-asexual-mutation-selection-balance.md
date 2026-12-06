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

## Depends on

- [Poisson law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure.md)

## Proof depends on

- [Finite sums of independent Poisson variables are Poisson](../../../Probability/distributions/discrete/poisson-distribution/has-law-sum-poisson-measure.md)

## Proof sketch

Derived here; Johnson obtains the equilibrium from his recursions for selection and mutation written in Laplace
transforms, his (5), (7) and (8)–(10). If $K$ has the Poisson law with mean $\lambda$, selection gives the class
of individuals with $k$ mutations the frequency

$$\frac{e^{-\lambda}\lambda^k(1 - s)^k/k!}{\sum_{j \ge 0} e^{-\lambda}\lambda^j(1 - s)^j/j!} = e^{-\lambda(1 - s)}\frac{(\lambda(1 - s))^k}{k!},$$

since the denominator is $e^{-\lambda s}$; this is the Poisson law with mean $\lambda(1 - s)$. Mutation then adds an
independent Poisson number of mutations with mean $U$, and a sum of independent Poisson variables is Poisson with
the sum of the means, so in the next generation $K$ has the Poisson law with mean $\lambda(1 - s) + U$. This mean
equals $\lambda$ exactly when $\lambda = U/s$. For that law, $\mathbb E[(1 - s)^K] = e^{-\lambda s} = e^{-U}$ and
$\mathbb P(K = 0) = e^{-\lambda} = e^{-U/s}$.

## Remarks

Johnson's model is an effectively infinite, strictly asexual population with discrete, non-overlapping generations,
selection followed by mutation and the census after mutation and before selection; each individual contributes to
the next generation in proportion to its fitness, the number of new mutations per individual and generation is
Poisson with mean $U$, independently of fitness, and the number of loci is effectively infinite, so that there is no
back mutation (pp. 2390–2391). In his parametrization a mutation with effect $\sigma > 0$ on log-fitness multiplies
fitness by $e^{-\sigma}$ rather than by $1 - \sigma$ (p. 2390). He notes that equilibrium fitness distributions
exist for any maximum fitness present in the population and, without loss of generality, takes the fittest genotype
present to have fitness $1$; the mean fitness is then $e^{-U}$ (p. 2391). For effects in $n$ classes, a fraction
$\alpha_i$ of the mutations having effect $\sigma_i$ (his $s_i$), the numbers of mutations in the different classes
are at equilibrium independently Poisson distributed with means $\alpha_iU/(1 - e^{-\sigma_i})$, his (10); for a
single class of mutation this is identical to Haigh's (1978) result, because $1 - e^{-\sigma_i}$ is the selection
coefficient in the classical sense (p. 2391). For a population free of mutations at time $0$, Johnson gives the
dynamics, his (12), (14) and (16) (Section 3(a)(ii), pp. 2391–2392); for mutations of equal effect $\sigma$ he takes
$\tilde d(z) = e^{-\sigma z}$ (Section 4(a), p. 2393), which is $(1 - s)^z$. The mean fitness at time $t$ is then
$\exp(-U(1 - (1 - s)^t))$, his (14), stated for $t \ge 3$, and the limit of the dynamics as $t \to \infty$, his
(16), gives the same result as finding the equilibrium directly (p. 2392).

Gordo and Charlesworth state that with independent and identical effects of each mutation the equilibrium number of
mutations in a haploid population follows a Poisson distribution with mean $u/s$, where $u$ is the per genome
mutation rate and $s$ the selection coefficient against a deleterious mutation, and that the number of individuals
free of mutations in a large population of $N$ breeding adults is then $N\exp(-u/s)$ (p. 1379). For a haploid
asexual population at this equilibrium they take $\exp(-u/s)$ as the frequency of the least-loaded class, and note
that in a finite population the existence of the equilibrium requires $N\exp(-u/s) > 1$. When the least-loaded class
is lost, the mean fitness declines toward a new deterministic equilibrium value $(1 - s)e^{-u}$, and the net loss of
mean fitness would be $\Delta\bar w \approx se^{-u}$ if the distribution instantaneously recovered its Poisson
equilibrium with a new least-loaded class (p. 1380). By Johnson's remark, equilibria whose least-loaded class
carries $m \ge 1$ mutations exist (p. 2391), and the new equilibrium of Gordo and Charlesworth is one with $m = 1$
(pp. 1379–1380).

For asexual reproduction with a Poisson number of new mutations with mean $2M$ per individual and generation and any
fitnesses $w_i$ of individuals with $i$ mutant genes, Kimura and Maruyama show that at an equilibrium at which the
frequency of individuals with no mutant genes is unchanged the mean fitness is $w_0e^{-2M}$, their (3.3), so that
the mutational load is $1 - e^{-2M}$ when individuals with no mutant genes have the highest fitness, their (3.4)
(p. 1343). Johnson cites this as a population mean fitness of $e^{-U}$, regardless of the distribution or magnitude
of mutational effects or the degree of epistasis (p. 2389). Felsenstein calls the depression of mean fitness by the
mutation rate, independently of the selective effect of the mutant, the Haldane–Muller principle; he derives it at
one locus, (III-28)–(III-33), and for $n$ partially dominant loci with multiplicative fitnesses and no linkage
disequilibrium gives $\bar w \simeq (1 - 2u)^n \simeq e^{-2nu}$, (III-34) (Section III.7, pp. 156–157).

## Expansion

The following are derived here, not stated in the sources.

- Starting from the Poisson law with any mean $\lambda_0 \ge 0$, the law of $K$ stays Poisson, with means
  $\lambda_{t+1} = \lambda_t(1 - s) + U$, so that $\lambda_t - U/s = (1 - s)^t(\lambda_0 - U/s)$ and the law tends to
  the Poisson law with mean $U/s$. For Johnson's population free of mutations, $\lambda_0 = 0$, so that after $t$
  generations $K$ has the Poisson law with mean $(U/s)(1 - (1 - s)^t)$; with $\tilde d(z) = (1 - s)^z$, his (12)
  gives $\tilde f^{(t)}(z) = e^{U\phi^{(t)}(z)}$, the Laplace transform of this law in his variable $x = \sigma K$.
- The Poisson law with mean $U/s$ is the only equilibrium in which the mutation-free class is present. Let
  $G(z) = \mathbb E[z^K]$, $0 \le z \le 1$, be the generating function of an equilibrium law with
  $\mathbb P(K = 0) = G(0) > 0$. Selection and mutation give $G(z) = G((1 - s)z)\,e^{U(z - 1)}/G(1 - s)$, where
  $G(1 - s) = \bar w$. At $z = 0$ this gives $G(1 - s) = e^{-U}$, so $G(z) = G((1 - s)z)\,e^{Uz}$; iterating,
  $G(z) = G((1 - s)^nz)\exp\bigl(Uz\sum_{i < n}(1 - s)^i\bigr)$ for every $n$, and letting $n \to \infty$ gives
  $G(z) = G(0)\,e^{Uz/s}$. Then $G(1) = 1$ gives $G(0) = e^{-U/s}$ and $G(z) = e^{(U/s)(z - 1)}$.
- For each $m \ge 1$ there is at most one equilibrium whose least-loaded class carries $m$ mutations (on their
  existence, see the remarks): the same argument applied to $K - m$, whose selection weights $(1 - s)^{K - m}$
  differ from $(1 - s)^K$ by a constant factor, shows that $K - m$ has the Poisson law with mean $U/s$.

## Sources

- T. Johnson, "The approach to mutation–selection balance in an infinite asexual population, and the evolution of mutation rates", *Proc. R. Soc. Lond. B* 266 (1999), 2389–2397, <https://doi.org/10.1098/rspb.1999.0936>: Section 1, p. 2389 (the equilibrium mean fitness $e^{-U}$, after Kimura and Maruyama); Section 2(a)–(c), pp. 2390–2391 (the model, and the recursions (4)–(7) for selection and mutation); Section 3(a), p. 2391, (8), and Section 3(a)(i), p. 2391, (9) and (10) (the equilibrium, and the comparison with Haigh (1978)); Section 3(a)(ii), pp. 2391–2392 (the approach to equilibrium from a genetically homogeneous population, (11)–(16)); Section 4(a), p. 2393 (mutations of equal effect).
- I. Gordo and B. Charlesworth, "The degeneration of asexual haploid populations and the speed of Muller's ratchet", *Genetics* 154 (2000), 1379–1387, <https://doi.org/10.1093/genetics/154.3.1379>: introduction, p. 1379; "Approximation based on the diffusion equation", p. 1380 (the least-loaded class, and the new equilibrium mean fitness $(1 - s)e^{-u}$ after it is lost).
- M. Kimura and T. Maruyama, "The mutational load with epistatic gene interactions in fitness", *Genetics* 54 (1966), 1337–1351, <https://doi.org/10.1093/genetics/54.6.1337>: Section 3 "Asexual reproduction", p. 1343, (3.1)–(3.4).
- J. Felsenstein, *Theoretical Evolutionary Genetics* (GENOME 562 course text, University of Washington, version of December 2019), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section III.7 "Mutational Load", pp. 156–157, (III-28)–(III-34).
