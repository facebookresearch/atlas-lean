# Undecidability of polynomial-time ability in a single game

Fix the class of polynomial time bounds. Both uniform and adaptive model checking are undecidable even when the model template consists of one finite game, the coalition has two members and the objective has the form $\mathbf G\,p$ for an atomic proposition $p$. The game varies with the input. Here polynomial time means a bound $c(1+n+i)^d$ for some $c,d\in\mathbb N$, with $n,i$ measured as in the respective ability definition.

## Remarks

The source's claims beyond the statement above. For a singleton template, uniform and adaptive ability coincide (§5.3, opening paragraph, PDF p. 6); this page uses that agreement only for the polynomial-time class. The reduction in the proof of Theorem 5.3 (§5.3, PDF pp. 7–8) uses three players, coalition $\{1,2\}$ and the single proposition $\mathit{ok}$. The objective $\mathbf G\,\mathit{ok}$ requires it at every position starting with the initial state. The two members act on their own observation histories with perfect recall.

## Depends on

- [Model templates for computational strategies](model-templates-for-computational-strategies.md)
- [Computational strategies and their outcomes](computational-strategies-and-outcomes.md)
- [Uniform computational ability](uniform-computational-ability.md)
- [Adaptive computational ability](adaptive-computational-ability.md)
- [Model checking computational ability](model-checking-computational-ability.md)
- [Formulas of linear temporal logic](../../../../Logic/temporal-logic/linear-temporal-logic/formula.md)
- [The always operator of LTL](../../../../Logic/temporal-logic/linear-temporal-logic/always.md)

## Proof depends on

The reduction needs the results specified below.

## Expansion

- Supply undecidability of nonhalting for deterministic Turing machines started with a blank tape.
- Specify the three-player game attributed in §5.3 to Dima and Tiplea. Player $3$ can test a tape cell or a boundary between neighbouring cells. Give the observation relations and error transitions that force consistent reports of symbols and head movements. Establish that avoiding error forever corresponds to a computation that never halts.
- Account for the time bound in Theorem 5.3: implement the two local choices by recovering the relevant cell and simulation time from observations and simulating the required prefix. Include totality on inputs outside the simulated plays and the passage between the two strategy formats for a singleton.

## Related topics

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023, version read: [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), §2 (PDF p. 2, recall and always); §5.1, Definition 5.1 (PDF p. 6, inputs); §5.3, opening paragraph and Theorem 5.3 with its proof (PDF pp. 6–8, singleton case, players, safety objective, cell and boundary simulation and polynomial time); attribution of the construction in §5.3 to reference 21 (PDF pp. 7 and 9).
