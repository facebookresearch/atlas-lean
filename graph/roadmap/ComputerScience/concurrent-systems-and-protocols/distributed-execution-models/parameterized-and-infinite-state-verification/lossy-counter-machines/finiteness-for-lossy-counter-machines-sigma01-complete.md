# Finiteness of reachability sets of lossy counter machines is Σ⁰₁-complete

Whether a lossy counter machine reaches only finitely many configurations from a given one is $\Sigma^0_1$-complete, and the complementary question whether it has an unbounded run is $\Pi^0_1$-complete. Undecidability of finiteness is due to Mayr.

**Problems (Schnoebelen).** For a lossy counter machine $M$ and a configuration $\sigma_0$:

- *Finiteness:* is the reachability set $\mathrm{Post}^\ast(\sigma_0)$ finite, equivalently, is there a bound $N$ with $|\sigma| \le N$ for every reachable $\sigma$, where $|\sigma|$ is the sum of the counter values?
- *Unbounded run:* is there an infinite run from $\sigma_0$ that visits infinitely many different configurations?

The two problems are complementary: if $\mathrm{Post}^\ast(\sigma_0)$ is infinite, König's lemma applied to the runs that visit no configuration twice yields an infinite such run.

**Theorem (Schnoebelen).** Finiteness is $\Sigma^0_1$-complete and unbounded run is $\Pi^0_1$-complete for lossy counter machines.

The same source shows that uniform finiteness (finiteness from every configuration) is $\Pi^0_2$-complete.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [Σ_n sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Π_n sets](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Halting is undecidable](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)
- [König's lemma for finitely branching graphs](../../../petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [A counter machine on a budget](budgeted-counter-machine.md)
- [The bankruptcy-restart counter machine](bankruptcy-restart-machine.md)
- [First budget records certify reliable runs](first-budget-record-reliable-run.md)
- [Unbounded reliable runs lift to bankruptcy-restart runs](unbounded-reliable-run-lifts.md)

## Expansion

For the upper bound asserted in Theorem 6.1 and used in Section 6.2, $\mathrm{Post}^\ast(\sigma_0)$ is finite if and only if some finite set of configurations contains $\sigma_0$ and is closed under lossy successors. If the reachability set is finite, it is itself such a set; conversely, every such set contains all reachable configurations. The lossy successors of a configuration form a finite set that can be computed from the machine and the configuration, so closure of a finite candidate is decidable. Existence of a finite candidate is therefore a $\Sigma^0_1$ condition, and the complementary unbounded-run problem is in $\Pi^0_1$ by Section 6.

For the reverse implication of Proposition 7.5, the first-budget-record lemma gives finite reliable runs from the all-zero initial configuration of $M$ to configurations of every positive size. In the deterministic case these runs are prefixes of the same unbounded run. In general, delete repeated configurations from the finite runs and apply König’s lemma to the finitely branching tree of repetition-free reliable runs. The resulting infinite branch visits infinitely many distinct configurations; its counter sums are unbounded because there are only finitely many configurations of any bounded size.

Corollary 7.6 still requires the $\Pi^0_1$-completeness, under computable many-one reductions, of the existence of an unbounded reliable run of a Minsky machine from a designated location with all counters zero. The source invokes this premise without proving it. The run equivalence transfers $\Pi^0_1$-hardness to lossy unbounded runs, and complementation gives $\Sigma^0_1$-hardness of lossy finiteness.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, <https://doi.org/10.1007/978-3-642-15349-5_4>; Section 6 (problem definitions, Theorems 6.1 and 6.2) and Sections 7.1 and 7.4 (budgets, Proposition 7.5 and Corollary 7.6), read in the open-access copy at <http://www.lsv.fr/Publis/PAPERS/PDF/phs-rp10.pdf>.
- Richard Mayr, "Undecidable problems in unreliable computations", *Theoretical Computer Science* 297(1–3), pp. 337–354, 2003, doi:[10.1016/S0304-3975(02)00646-1](https://doi.org/10.1016/S0304-3975(02)00646-1), credited by Schnoebelen (introduction) with the undecidability of finiteness; not read, cited beside the copy read above.
