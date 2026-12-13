# Quantum phase estimation

Given an eigenstate of a unitary, phase estimation uses controlled powers of the unitary to write its eigenphase into the relative phases of a control register. An inverse Fourier transform turns those phases into a binary estimate. An exactly representable phase is recovered with certainty; otherwise a nearest estimate on the circle is observed with probability at least $4/\pi^2$.

- [Controlled powers of a unitary](controlled-powers.md)
- [Phase-estimation circuit](circuit.md)
- [Control register after the controlled powers](control-register-state.md)
- [Probability of a phase-estimation outcome](outcome-probability.md)
- [Exact readout of a binary eigenphase](exact-readout.md)
- [Nearest binary phase estimate](nearest-readout.md)
- [Phase-estimation readout within one grid spacing](one-grid-spacing.md)
- [Estimating an eigenphase to prescribed precision](prescribed-precision.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, [arXiv:1907.09415v6](https://arxiv.org/abs/1907.09415v6), §4.6, Fig. 4.2.
- R. Cleve, A. Ekert, C. Macchiavello and M. Mosca, “Quantum algorithms revisited”, *Proc. R. Soc. Lond. A* **454** (1998), 339–354; [arXiv:quant-ph/9708016v1](https://arxiv.org/abs/quant-ph/9708016v1), §5, Eqs. (5.1)–(5.4).
