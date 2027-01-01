# Background selection reduces the effective size to the mutation-free class

Consider an asexual haploid population of census size $N$ with no recombination. In the deterministic
model used for comparison, selection weights individuals carrying $k$ deleterious mutations by their
fitness $(1-s)^k$, where $0<s<1$. Offspring inherit the parental mutations and acquire an independent
Poisson number of new deleterious mutations with mean $U>0$ per genome per generation.

At mutation–selection balance, suppose selection is strong relative to drift in the mutation-free
class ($N s e^{-U/s} \gg 1$). The background selection approximation treats the neutral genealogy as
that of the mutation-free class alone. It predicts the following effective population size $N_e$ for
linked neutral variation:

$$N_e \approx N e^{-U/s}.$$

The exponential factor is the [exact mutation-free frequency at the infinite-population Poisson equilibrium](poisson-equilibrium-of-asexual-mutation-selection-balance.md).
The reduction in effective size is approximate and does not cover recombination or diploid selection
with heterozygous effects.

## Depends on

- [One generation of selection and Poisson mutation](generation.md)

## Proof depends on

- [Exact mutation-free frequency $e^{-U/s}$ at the Poisson equilibrium](poisson-equilibrium-of-asexual-mutation-selection-balance.md)

## Expansion

Specify the finite-population reproduction and sampling rules and the statistic of the neutral
genealogy that defines $N_e$. State a limit theorem giving the scaling of $N$, $U$ and $s$ under
which the genealogy reduces to that of the mutation-free class and $N_e/(N e^{-U/s})$ tends to one.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VIII.8, p. 398, "Background selection" (for tightly linked loci, approximately a reduction of the effective population size to the fraction of mutation-free haplotypes, after Charlesworth (1994)).
