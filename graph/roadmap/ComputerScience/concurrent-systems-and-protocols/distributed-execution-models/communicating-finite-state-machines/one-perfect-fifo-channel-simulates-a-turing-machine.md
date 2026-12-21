# One perfect FIFO channel simulates a Turing machine

A finite controller can use a single reliable queue in place of a Turing machine tape. It can bring a cell to the head of the queue by rotating the stored tape, moving symbols from the front to the back.

**Simulation.** Given a deterministic single-tape Turing machine $T$ with finite control and finite tape alphabet, and a finite input word $x$, one can effectively construct a channel machine with one channel, an initial configuration $(q_0,w_0)$ and a control state $q_f$ such that

$$
T\text{ halts on }x
\quad\Longleftrightarrow\quad
\exists w\in A^*,\quad (q_0,w_0)\to^*(q_f,w).
$$

Here $A$ is the machine's message alphabet and only perfect steps are allowed. There is no test on the final queue contents.

For this formulation, finite control means a finite table covering the start state and closed under all listed transitions. Use the actions of [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md): each entry either halts or gives a next state and an action (write a symbol, move left or move right). The head starts at the beginning of $x$ on a tape otherwise blank in both directions, on a blank for $x=\varepsilon$. Every halt counts as acceptance. The initial queue word is part of the constructed configuration, not a prescribed empty queue.

## Depends on

- [Codes for single-tape machines](../../../../TheoryOfComputation/turing-machines/universal-machines/codes-for-single-tape-turing-machines/code.md)
- [Halting of a single-tape machine](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)
- [Perfect steps on one FIFO channel](perfect-steps-on-one-fifo-channel.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, [*Verifying Lossy Channel Systems has Nonprimitive Recursive Complexity*](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/Sch-IPL2002.pdf), author's copy, §2, p. 3, immediately before §2.1 (faithful simulation by one channel and rotation of the tape). Journal edition: *Information Processing Letters* 83(5), 2002, [pp. 251–261](https://doi.org/10.1016/S0020-0190(01)00337-4) (not read; unverified).
- Schnoebelen credits the simulation to [D. Brand and P. Zafiropulo, *On Communicating Finite-State Machines*](https://doi.org/10.1145/322374.322380), *Journal of the ACM* 30(2), 1983, pp. 323–342 (not read; unverified).
- K. Alpernas, R. Manevich, A. Panda, M. Sagiv, S. Shenker, S. Shoham and Y. Velner, [*Abstract Interpretation of Stateful Networks*](https://arxiv.org/pdf/1708.05904v3), arXiv:1708.05904v3, Appendix B, p. 22, proof of Theorem 2(ii) (simulation with acceptance as the target event). Proceedings edition: *Static Analysis*, SAS 2018, LNCS 11002, Springer, [pp. 86–106](https://doi.org/10.1007/978-3-319-99725-4_8) (not read; unverified).
