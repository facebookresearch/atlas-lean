# The run of a two-counter program from zero

A program $M=(I_0,\ldots,I_T)$ has a final halt instruction $I_T$. At each index $k<T$ the instruction is an increment of register $i\in\{0,1\}$, an unconditional jump to an index $j\in\{0,\ldots,T\}$, or a zero-test with decrement on register $i$ and jump target $j$. A configuration $(k,l,m)$ gives the instruction index and the contents $l,m\in\mathbb N$ of registers $0,1$.

The run $f_M$ starts with $f_M(0)=(0,0,0)$. Given $f_M(t)$, the instruction at its current index determines $f_M(t+1)$:

- An increment adds one to the selected register and advances to $k+1$.
- An unconditional jump goes to $j$ without changing either register.
- A zero-test with decrement goes to $j$ without changing either register if the selected register is zero. Otherwise it subtracts one from that register and advances to $k+1$.
- At halt the configuration stays fixed.

A register not updated by the instruction retains its value. Halting means that some $f_M(t)$ has instruction index $T$; this includes $t=0$ for a program consisting only of halt.

## Depends on

- [Counter-machine states](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/counter-state.md)

## Proof depends on

None.

## Sources

- G. Aucher and T. Bolander, [“Undecidability in Epistemic Planning,” IJCAI 2013](https://www.ijcai.org/Proceedings/13/Papers/015.pdf#page=4), §4, Definition 8: the instruction set, the recursion from zero, and halting.
- A. Burigana, P. Felli, M. Montali and N. Troquard, [“A Semantic Approach to Decidability in Epistemic Planning,” ECAI 2023](https://cris.unibo.it/bitstream/11585/963908/2/FAIA-372-FAIA230286.pdf), §4.1, p. 324; [extended version, Appendix B.1.2, Definition B.1](https://arxiv.org/pdf/2307.15485v1#page=10) and the recursion for $f_M$ on the following page.
