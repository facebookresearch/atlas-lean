# An epistemic action for a cellular transition rule

Let $f$ be the three-neighbor rule of a cellular automaton on the 18 symbols encoded by $p_1,\ldots,p_5$, and let $H$ mark even cells. The action $F_f$ has seven events $e_{-3},\ldots,e_3$ with actual event $e_0$. Their S5 relations join consecutive events with labels $b,a,b,a,b,a$ from left to right; no other distinct events are related. Write $D_x=\neg K_x\neg H$ for “agent $x$ considers an even world possible.” The preconditions are $\neg D_a$ at the three negative events, $D_a\land D_b$ at $e_0$, and $\neg D_b$ at the three positive events.

Events $e_{-2},e_2$ set $H$ to true; the other events preserve it. Every event except $e_0$ sets all five symbol bits to false. To specify $e_0$, fix Boolean formulas for the five output bits of $f$ on triples of symbol codes. Evaluate these formulas on the left, current and right bit vectors. The current bits are the local atoms. At an $H$-world the left and right inputs for bit $p_i$ are respectively

$$
\langle b\rangle(\neg H\land p_i),\qquad \langle a\rangle(\neg H\land p_i).
$$

At a $\neg H$-world the inputs are instead $\langle a\rangle(H\land p_i)$ and $\langle b\rangle(H\land p_i)$. Here $\langle x\rangle\theta=\neg K_x\neg\theta$. The resulting five Boolean values are the postconditions for the symbol bits. For Smith's transition rule this action is denoted by $F_{\mathrm{Smith}}$.

## Depends on

- [Epistemic actions with preconditions and postconditions](epistemic-planning-problem.md)
- [The cell-symbol code and parity marker](finite-linear-state-encoding.md)
- [Cellular automata and local rules](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/cellular-automaton.md)
- [Smith's cellular automaton simulating Minsky's machine](smith-halting-encoding.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §2, Definition 2 and the convention for omitted postconditions, p. 4781; §3.3, Figure 3 and the bit postconditions, p. 4783.
