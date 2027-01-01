# Qualitative reachability is undecidable for linear stochastic hybrid systems with exponential delays

For [linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md), given with a state $s$ whose coordinates are rational and a set $B$ of locations in the encoding fixed on that page, each of the following problems is undecidable:

1. whether $\Pr_s(\mathsf F B)=1$;
2. whether $\Pr_s(\mathsf F B)=0$, that is, whether $s$ lies in the avoid-set of $B$;
3. for a fixed rational $\epsilon$ with $0<\epsilon<\frac12$ and a given rational $p$, whether $|\Pr_s(\mathsf F B)-p|<\epsilon$.

Undecidability holds already for systems with five variables, slopes $1$ and $2$, and a set $B$ with one location.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are simulated almost surely by stochastic hybrid systems](counter-machines-simulated-by-stochastic-hybrid-systems.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

A good expansion states the three reductions from the halting problem for two-counter machines started with zero counters separately, using that the reachability probability of the simulating system is $0$ or $1$.

## Sources

- The result is derived here.
