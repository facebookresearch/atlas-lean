# One fixed action suffices for undecidable planning over finite S5 models

For two agents $a,b$, the epistemic planning problem over finite pointed S5 models is undecidable even with at most six atomic propositions, a fixed repertoire consisting of the single action $F_{\mathrm{Smith}}$, and the fixed goal

$$
\widehat C_{\{a,b\}}\,\operatorname{wenc}(h_{\mathrm{Smith}}).
$$

Only the finite initial state is input: its worlds, actual world, two equivalence relations and valuation. The question is whether some finite sequence of repetitions of the action, possibly empty, has a defined product update satisfying the goal. The action simulates Smith's cellular rule; the goal asks whether a world reachable by the agents' relations satisfies the modal test for the fixed halting word. The action is one pointed event model, not one public event.

## Proof sketch

The finite linear states used in the reduction are themselves finite S5 states. The same action, goal and six propositions already give an undecidable problem on those inputs.

## Depends on

- [The epistemic planning problem](epistemic-planning-problem.md)
- [The action for Smith's cellular rule](cellular-transition-action.md)
- [The modal cell-word formula](modal-cell-word-formula.md)
- [The fixed halting word](smith-halting-encoding.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Fixed-action reachability on finite linear states is undecidable](finite-linear-fixed-action-reachability.md)

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), *Proceedings of IJCAI 2018*, pp. 4780–4786, [doi:10.24963/ijcai.2018/664](https://doi.org/10.24963/ijcai.2018/664), §3.3, p. 4783, Corollary 1 following Theorem 2.
