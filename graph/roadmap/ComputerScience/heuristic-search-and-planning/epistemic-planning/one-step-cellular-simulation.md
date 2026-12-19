# One product update simulates one cellular step

Let $c$ be a configuration of an 18-symbol, three-neighbor cellular automaton with local rule $f$ and quiescent blank $B$, so $f(B,B,B)=B$. In the general encoding of §3.2, the support word of $c$ has length strictly less than $2n-3$. Let $S$ be its finite linear encoding on $[-n,n]$: the symbol bits give the cells on this interval, the terminal and preterminal worlds encode $B$, and all cells outside the interval are blank. Use the pointed action $F_f$ whose central event implements $f$ on the bits and whose six other events act at the tips.

Then the product update $S\otimes F_f$ is defined and is isomorphic as a pointed epistemic model to a finite linear state on $[-n-2,n+2]$ encoding the successor of $c$. At position $i$ the successor's symbol is $f(c(i-1),c(i),c(i+1))$.

## Proof sketch

The central event copies each nonterminal world and updates its bits using its two neighbors. At the left tip, three events retain the tip and append two worlds; the three events at the right tip do the same there. The new outer symbol bits are blank, and the parity marker and alternating agent relations keep the extended state linear.

For Theorem 2 the authors start the simulation from the [prescribed input state](finite-linear-state-encoding.md) $S_\alpha$. Its padded input has length $2n-3$, as distinct from the strict support-length hypothesis in the general encoding clause.

## Depends on

- [Finite linear states encoding cellular configurations](finite-linear-state-encoding.md)
- [The seven-event cellular transition action](cellular-transition-action.md)
- [Product update of a pointed state](epistemic-planning-problem.md)
- [The global transition of a cellular automaton](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/global-trans.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.2, pp. 4782–4783 (encoding); §3.3, p. 4783, opening simulation statement, Figure 3, tip extension and bit update.
