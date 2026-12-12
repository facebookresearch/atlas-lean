# From Minsky's machine to Smith's halting pattern

This part of the reduction identifies the input encoding and halting pattern for one particular cellular automaton, not an automaton supplied with the input. Its construction starts with Minsky's universal Turing machine with four tape symbols and seven control states. Smith's simulation of an $m$-symbol, $n$-state machine uses a line of cells with $m+2n$ symbols: the tape symbols and two symbols for each control state. Each cell reads itself and its two neighbors, and the tape blank is the quiescent cell symbol. The Minsky machine thus gives the 18-symbol automaton $A_{\mathrm{Smith}}$.

## Expansion

Describe the finite-word encoding of initial machine configurations, Smith's simulation of a head move, and the identification of the halting instruction with the fixed word $h_{\mathrm{Smith}}$. Lê Cong, Pinchinat and Schwarzentruber identify the latter as $q_3 0$ in the notation of Minsky's table. The encoding must distinguish the machine's halting instruction from the intermediate cell symbols used during a simulated move.

## Depends on

- [Turing machine state and symbol counts and blank-background universality](../../../TheoryOfComputation/turing-machines/universal-machines/small-universal-turing-and-register-machines/state-symbol-complexity-of-universal-turing-machines.md)
- [Cellular automata and their local rules](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/cellular-automaton.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.1, p. 4782, paragraph preceding Theorem 1 and footnote 5 (citing M. Minsky, *Computation: Finite and Infinite Machines*, 1967, Table 14.8-1, p. 279, and A. R. Smith's 1968 simulation).
- A. R. Smith III, [Simple Computation-Universal Cellular Spaces](https://doi.org/10.1145/321650.321652), *Journal of the ACM* 18 (1971), pp. 339–353, Theorem 4, Figure 4 and Corollary 4.1 (head-move encoding, quiescent blank and alphabet size).
