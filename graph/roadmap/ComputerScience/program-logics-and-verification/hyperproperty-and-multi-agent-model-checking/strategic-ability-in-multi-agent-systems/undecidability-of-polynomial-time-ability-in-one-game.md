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

- [The Dima–Ţiplea game of a Turing machine](dima-tiplea-game-of-a-turing-machine.md)
- [Halting on the empty word is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word-is-undecidable.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computable predicates are closed under negation](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/computable-pred-not.md)

The reduction also needs the results specified below.

## Expansion

- Carry the undecidability of halting on the empty word from the machines with a left end marker of the linked page to the machines of the [Dima–Ţiplea game](dima-tiplea-game-of-a-turing-machine.md), which have no end marker and halt when the transition function is undefined or when the head moves left from the first cell, so that nonhalting on the blank tape is undecidable for them.
- Establish that the coalition $\{1,2\}$ has perfect-recall strategies on the observations of its members that keep $\mathit{ok}$ true forever from $s_{\mathrm{init}}$ in the Dima–Ţiplea game of $M$ exactly when $M$ does not halt on its blank tape. The only complete proof read is in the preprint of Dima and Ţiplea (§3, the claim on p. 5 and its proof on pp. 11–16), which has no journal reference and assumes, without loss of generality, that $M$ never returns to $q_0$; §5.3 recalls the construction (PDF pp. 7–8).
- Account for the time bound in Theorem 5.3: implement the two local choices by recovering the relevant cell and simulation time from observations and simulating the required prefix. Include totality on inputs outside the simulated plays and the passage between the two strategy formats for a singleton.
- Show that the game, written in the representation of model templates, is computed from the machine.

## Related topics

- [Halting is undecidable](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- Catalin Dima and Wojciech Jamroga, *Computationally Feasible Strategies*, AAMAS 2023 (not read; unverified); read in [arXiv:2310.17234v1](https://arxiv.org/pdf/2310.17234v1), whose numbering is used: §2 (PDF p. 2, recall and always); §5.1, Definition 5.1 (PDF p. 6, inputs); §5.3, opening paragraph and Theorem 5.3 with its proof (PDF pp. 6–8, singleton case, players, safety objective, cell and boundary simulation and polynomial time); attribution of the construction in §5.3 to reference 21 (PDF pp. 7 and 9).
- Cătălin Dima and Ferucio Laurenţiu Ţiplea, *Model-checking ATL under imperfect information and perfect recall semantics is undecidable*, 2011, a preprint without a journal reference, read in [arXiv:1102.4225v1](https://arxiv.org/abs/1102.4225v1): §3, the Turing machines considered and their halting (pp. 5–6), and the claim of §3 (p. 5) with its proof (pp. 11–16).
