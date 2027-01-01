# Undecidability of uniform ability over generated game families

Fix a class $\mathcal C$ of time bounds containing the linear bounds $O(n)$. Model checking uniform $\mathcal C$-ability is undecidable even for a singleton coalition and an objective of the form $\mathbf G\neg p$ for an atomic proposition $p$. In the two-argument notation for strategy time, this page reads $O(n)$ as bounds $f(n,i)\le c(1+n)$ for some constant $c$ and all encoded model and history lengths $n,i$, respectively.

The input supplies a terminating generator for a countable family of finite games. The bound concerns the strategy, not this generator.

## Remarks

The source's claims beyond the statement above. In the reduction of the proof of Theorem 5.2 (§5.2, PDF p. 6) there is only one player $a$, with only the action $\mathit{idle}$. The coalition is $\{a\}$ and the objective is $\mathbf G\neg\mathit{accepting}$: the designated proposition must be false at every position, including the initial one. The only strategy, which returns $\mathit{idle}$ on every input, runs in constant time.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)
- [Computational strategies and their outcomes](computational-strategies-and-outcomes.md)
- [Uniform computational ability](uniform-computational-ability.md)
- [Model checking computational ability](model-checking-computational-ability.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)

## Proof depends on

- [Halting on the empty word is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word-is-undecidable.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under negation](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-pred-not.md)
- [Prefix games of the run of a Turing machine](prefix-games-of-a-machine-run.md)

## Expansion

- Supply a computable map from the deterministic Turing machines with a left end marker to valid input triples of the problem: a generator of the [prefix-game template](prefix-games-of-a-machine-run.md) of the machine, the formula $\mathbf G\neg\mathit{halted}$ and the coalition $\{a\}$.
- Supply the equivalence, for a machine $T$, of three conditions: $T$ does not halt on the empty word; in every prefix game of $T$ the outcome from the initial state satisfies $\mathbf G\neg\mathit{halted}$; the coalition $\{a\}$ has uniform $\mathcal C$-ability for $\mathbf G\neg\mathit{halted}$ in the prefix-game template of $T$.
- Supply the step from a decider of the uniform model-checking problem, which need halt only on valid inputs, to a decider of nonhalting, by running it on the images under the map of the first item. [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md) covers only deciders that halt on every input.

## Related topics

- [Undecidability of polynomial-time ability in a single game](undecidability-of-polynomial-time-ability-in-one-game.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, always); §§5.1–5.2, Definition 5.1 and Theorem 5.2 with its proof (PDF p. 6, class threshold, one player, idle action and objective).
