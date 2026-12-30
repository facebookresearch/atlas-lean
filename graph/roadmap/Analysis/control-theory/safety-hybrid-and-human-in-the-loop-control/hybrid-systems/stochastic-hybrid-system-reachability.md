# Qualitative reachability for stochastic hybrid systems with simple features is undecidable

For hybrid systems whose delays, edge choices and resets are drawn at random, deciding whether a target set is reached with probability one, or with probability zero, is undecidable already with continuous delay distributions, linear guards and positive integer slopes; so is approximating the reachability probability within any precision below one half.

**Stochastic hybrid systems.** A hybrid system has finitely many locations, real variables $x_1, \ldots, x_n$, a continuous flow function for each location, location invariants, and edges with guards and reset relations. A stochastic hybrid system adds, for each state, a probability distribution on the delay before leaving the location (supported on the delays after which some edge is enabled), a distribution on the enabled edges giving positive weight to each, and for each edge a distribution on the possible resets. From an initial distribution $\mu$ this defines a probability measure on runs; $\Pr_\mu(\mathsf F B)$ is the probability that a run visits a measurable target set $B$. The source does not fix a finite input format for the distributions, guards and target sets; the theorem concerns the systems with the features it lists. The finitely presented systems of [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md) have continuous delay distributions and positive integer slopes, and their guards are conjunctions of linear inequalities between integer combinations of the variables and integers; [their qualitative reachability is undecidable](qualitative-reachability-for-linear-stochastic-hybrid-systems.md) by a reduction derived on that page.

**Theorem (Bouyer, Brihaye, Randour, Rivière and Vandenhove).** The qualitative reachability problems, deciding whether $\Pr_\mu(\mathsf F B) = 1$ and whether $\Pr_\mu(\mathsf F B) = 0$, are undecidable for stochastic hybrid systems with purely continuous distributions on time delays, guards that are linear comparisons of variables and constants, and positive integer slopes for the flow of the variables. The approximate quantitative reachability problem, deciding for rational $p$ and $\epsilon > 0$ whether $|\Pr_\mu(\mathsf F B) - p| < \epsilon$, is undecidable for these systems as well, for every fixed precision $\epsilon < 1/2$.

It follows that deciding whether a state lies in the avoid-set of $B$, the states from which $B$ is reached with probability $0$, is undecidable too.

## Depends on

- [Linear stochastic hybrid systems with exponential delays](linear-stochastic-hybrid-systems-with-exponential-delays.md)
- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Qualitative reachability is undecidable for linear stochastic hybrid systems with exponential delays](qualitative-reachability-for-linear-stochastic-hybrid-systems.md), for a finitely presented class whose guards may combine several variables.

## Expansion

The source describes its reduction from two-counter machines without giving the proof, and it fixes no finite input format. A good expansion fixes such a format for the systems with the listed features and compares it with the class of [the finitely presented case](qualitative-reachability-for-linear-stochastic-hybrid-systems.md), in particular whether the guards there are linear comparisons in the sense of the source.

## Remarks

The source's claims beyond the statement above.

- The same paper shows that both qualitative problems become decidable for cycle-reset stochastic hybrid systems (those with a strong reset on every cycle) that are definable in an o-minimal structure with a decidable theory, under a further technical assumption (Proposition 3.15), for instance for such systems definable over the real algebraic numbers.

## Sources

- Patricia Bouyer, Thomas Brihaye, Mickael Randour, Cédric Rivière and Pierre Vandenhove, "Decisiveness of stochastic systems and its application to hybrid models", in *Proceedings of the 11th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2020)*, Electronic Proceedings in Theoretical Computer Science 326, 2020, pp. 149–165, <https://doi.org/10.4204/EPTCS.326.10>; read as arXiv:2001.04347v2, <https://arxiv.org/abs/2001.04347v2>: Definition 2.2 of the qualitative and quantitative reachability problems in Section 2, Definitions 3.1 and 3.3 and Proposition 3.6 ("Undecidability of SHSs") with the discussion around it, Definition 3.7 and Proposition 3.15 in Section 3, of that version.
