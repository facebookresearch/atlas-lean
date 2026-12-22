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

The reduction needs the results specified below.

## Expansion

- Supply undecidability of nonhalting for deterministic Turing machines started with a blank tape. Identify halting with reaching the accepting configuration in the source reduction.
- Specify the generator of games for finite prefixes of the unique computation in §5.2, including total transitions at the last state and the case of a computation that has already halted.
- Verify the equivalence in Theorem 5.2 between nonhalting and safety on all prefixes for the constant-time strategy that always returns $\mathit{idle}$.

## Related topics

- [Undecidability of polynomial-time ability in a single game](undecidability-of-polynomial-time-ability-in-one-game.md)
- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, always); §§5.1–5.2, Definition 5.1 and Theorem 5.2 with its proof (PDF p. 6, class threshold, one player, idle action and objective).
