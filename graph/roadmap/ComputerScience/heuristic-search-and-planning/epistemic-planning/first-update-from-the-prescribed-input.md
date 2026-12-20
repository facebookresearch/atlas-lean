# The first cellular update from the prescribed input state

The reduction starts from a finite word $\alpha$ on a blank background. Its prescribed pointed state $S_\alpha$ places the padded word of length $L$ on a chain of radius $n=(L+3)/2$, with the actual world at $0$. The first update uses $F_{\mathrm{Smith}}$, the fixed action for Smith's cellular rule. The setup includes the seven-world input with $n=3$ and three consecutive nonblank cells.

## Expansion

For each prescribed $S_\alpha$, account for the first product $S_\alpha\otimes F_{\mathrm{Smith}}$: verify that it is defined and identify its pointed frame and symbol bits with a finite linear encoding of the first cellular successor. Include inputs whose support word has length $2n-3$, without assuming the strict inequality for the initial state. For plans with further updates, verify the support and endpoint conditions needed to continue the simulation from this successor.

## Depends on

- [The prescribed finite linear input state](finite-linear-state-encoding.md)
- [Smith's cellular automaton](smith-halting-encoding.md)
- [The fixed action for Smith's transition rule](cellular-transition-action.md)
- [Product update of a pointed state](epistemic-planning-problem.md)
- [The global cellular transition](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/global-trans.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.2, pp. 4782–4783, support-length clause, seven-world example and construction of $S_\alpha$; §3.3, p. 4783, Figure 3, simulation and proof of Theorem 2.
