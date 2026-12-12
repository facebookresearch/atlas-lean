# Recognizing Smith's halting word on a finite chain

The goal test in the reduction connects two notions of occurrence: a copy of the fixed halting word $h_{\mathrm{Smith}}$ in the blank-background cellular configuration, and satisfaction of $\widehat C_{\{a,b\}}\operatorname{wenc}(h_{\mathrm{Smith}})$ in its finite linear encoding. Here $a,b$ are the agents, $\widehat C$ searches the component of the actual world, and $\operatorname{wenc}$ reads the symbol bits using alternating agent modalities.

## Expansion

Account for both directions of this test on the encoded configurations used in Theorem 2. Relate a starting cell to a world on the chain, track the parity change at each letter, and account for the terminal and preterminal blanks when the test finishes. The halting word is fixed; an arbitrary query word is not an additional input to the reduction.

## Depends on

- [The fixed halting word](smith-halting-encoding.md)
- [Finite linear states encoding cellular configurations](finite-linear-state-encoding.md)
- [The two parity branches of the word formula](modal-cell-word-formula.md)
- [Semantics of common knowledge](epistemic-planning-problem.md)

## Proof depends on

None.

## Sources

- S. Lê Cong, S. Pinchinat and F. Schwarzentruber, [Small Undecidable Problems in Epistemic Planning](https://www.ijcai.org/proceedings/2018/0664.pdf), IJCAI 2018, §3.1, Theorem 1 and footnote 5; §§3.2–3.3, pp. 4782–4783, endpoint padding, word formulas and the proof of Theorem 2.
