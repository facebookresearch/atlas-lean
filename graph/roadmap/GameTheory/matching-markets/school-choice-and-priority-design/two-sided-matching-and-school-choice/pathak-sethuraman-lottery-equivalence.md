# Single versus multiple lotteries for TTC

When schools are indifferent among students, running top trading cycles with independent school-specific lotteries produces the same random assignment as running it with a single common lottery, which is random serial dictatorship.

**Setting.** There are finite sets of students and schools, capacities $q_s\geq1$, strict student preferences over schools and being unassigned, and no school priorities. In the single-lottery mechanism a uniformly random order of students is drawn and used as every school's priority; top trading cycles with these priorities coincides with random serial dictatorship. In the multiple-lottery mechanism each school draws its own uniformly random order of students, independently across schools, and top trading cycles is run with these school-specific priorities. See [House allocation and trading-cycles mechanisms](../../allocation-through-exchange-cycles/trading-cycles/house-allocation-and-trading-cycles-mechanisms.md) for the trading-cycles procedure.

**Theorem (Pathak and Sethuraman 2011).** For every preference profile, the single-lottery and multiple-lottery top trading cycles mechanisms induce the same probability distribution over matchings.

## Expansion

- Reduce to the house allocation problem by splitting each school into $q_s$ copies with identical student rankings.
- Construct a probability-preserving correspondence, not a literal bijection of draws since the numbers of possible draws can differ, between the realizations of school-specific orders and single orders that maps each top trading cycles outcome to the same matching.
- Use the unified approach of Pathak and Sethuraman, through partitioned random priority and partitioned random endowment, to cover all intermediate lottery structures and conclude equality of the distributions.

## Depends on

- [House allocation and trading-cycles mechanisms](../../allocation-through-exchange-cycles/trading-cycles/house-allocation-and-trading-cycles-mechanisms.md)

## Proof depends on

None.

## Sources

- P. A. Pathak and J. Sethuraman, Lotteries in student assignment: An equivalence result, Theoretical Economics 6(1) (2011) 1-17: [doi:10.3982/te816](https://doi.org/10.3982/te816).
