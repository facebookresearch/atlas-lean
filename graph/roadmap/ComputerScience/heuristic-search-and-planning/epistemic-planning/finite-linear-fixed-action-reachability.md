# Fixed-action reachability on finite linear epistemic states is undecidable

Fix agents $a,b$, the five symbol bits and the parity marker, the cellular transition action $F_{\mathrm{Smith}}$, and Smith's halting word $h_{\mathrm{Smith}}$. On input a finite linear state $S$ over these six propositions, it is undecidable whether there is an $m\ge 0$ such that $m$ successive product updates by $F_{\mathrm{Smith}}$ are defined and their result satisfies

$$
\widehat C_{\{a,b\}}\,\operatorname{wenc}(h_{\mathrm{Smith}}).
$$

Here $\operatorname{wenc}$ is the parity-dependent modal word test. The dual common knowledge operator $\widehat C_{\{a,b\}}$ asks for a world reachable from the actual world by a finite path of $a$- or $b$-edges where that test holds. At $m=0$ the test with dual common knowledge is evaluated in $S$ itself.

## Proof sketch

Translate the input word $\alpha$ of the cellular reachability problem to the finite state $S_\alpha$. For a nonempty action sequence, the simulation must first account for the update from this prescribed input, then for the subsequent synchronous cellular steps. For an empty sequence the goal is tested directly in $S_\alpha$. The fixed goal searches the chain for the halting word, so a decision procedure for plans from $S_\alpha$ would decide the fixed-pattern problem.

## Depends on

- [Finite linear states and the encoding of an input word](finite-linear-state-encoding.md)
- [The action for Smith's cellular rule](cellular-transition-action.md)
- [The halting word in Smith's simulation](smith-halting-encoding.md)
- [The modal cell-word formula](modal-cell-word-formula.md)
- [Product update and common knowledge](epistemic-planning-problem.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of Smith's fixed-pattern reachability problem](smith-pattern-reachability.md)
- [The first cellular update from the prescribed input state](first-update-from-the-prescribed-input.md)
- [One product update simulates one cellular step](one-step-cellular-simulation.md)
- [Recognizing the fixed halting word on the encoded chain](halting-word-on-a-finite-chain.md)

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.3, p. 4783, Theorem 2 and its reduction from Theorem 1.
