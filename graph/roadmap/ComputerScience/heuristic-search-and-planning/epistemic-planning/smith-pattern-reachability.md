# Fixed-pattern reachability in Smith's cellular automaton is undecidable

Consider Smith's 18-symbol cellular automaton $A_{\mathrm{Smith}}$ simulating Minsky's four-symbol, seven-state universal Turing machine. Its alphabet $\Sigma$ contains a blank $B$, and its local rule $f:\Sigma^3\to\Sigma$ has $f(B,B,B)=B$. The successor of a configuration $c:\mathbb Z\to\Sigma$ has symbol $f(c(i-1),c(i),c(i+1))$ at each $i$.

Fix [Smith's halting word](smith-halting-encoding.md) $h_{\mathrm{Smith}}=q_3\,0$ in the notation of Minsky's Table 14.8-1. Given a finite word $\alpha$ over $\Sigma$, start with $\alpha$ on a line otherwise filled with blanks. It is undecidable whether some configuration after zero or more steps contains $h_{\mathrm{Smith}}$ in consecutive cells. Neither the automaton nor the halting word is part of the input.

## Proof sketch

The halting instruction of the simulated machine is recognized by a fixed word. The finite initial tape, rather than the machine or this word, varies with the computation.

## Depends on

- [The construction of Smith's automaton from Minsky's machine](smith-halting-encoding.md)
- [The global transition of a cellular automaton](../../../TheoryOfComputation/equivalence-of-models/cellular-automata/global-trans.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the single-tape machine halting problem](../../../TheoryOfComputation/computability/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md)

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.1, p. 4782, Definitions 5–6, Theorem 1 and footnote 5.
