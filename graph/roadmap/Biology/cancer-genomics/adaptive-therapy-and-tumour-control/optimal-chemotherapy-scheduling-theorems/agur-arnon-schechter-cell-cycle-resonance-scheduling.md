# Agur-Arnon-Schechter resonance theorem on scheduling cell-cycle-phase-specific drugs

For cell-cycle-phase-specific drugs given periodically, damage to normal tissue is minimized and selectivity maximized when the dosing period is an integer multiple of the host cells' mean cycle time: a resonance effect.

Consider host and malignant cell populations whose cells progress through a cell cycle of mean duration $T_h$ and $T_m$ respectively, with narrow cycle-time distributions as in the source, and a drug killing only cells in a sensitive phase, applied for a fixed duration once every period $\tau$. Let $\Lambda_h(\tau)$ and $\Lambda_m(\tau)$ be the long-run growth rates of the treated host and malignant populations.

**Theorem (Agur–Arnon–Schechter 1988).** Under the hypotheses above the long-run growth rates are explicit functions of $\tau$, and the host growth rate is maximal (toxicity minimal) at resonant periods

$$
\tau = kT_h, \qquad k \in \mathbb{N} ,
$$

where the same cohort of host cells escapes the sensitive phase at every dose; when $T_m$ is not commensurate with $T_h$ the malignant population cannot exploit the resonance, so the selectivity $\Lambda_h(\tau) - \Lambda_m(\tau)$ is largest near these periods, increasingly so for more variable malignant cycle times.

## Depends on

None.

## Proof depends on

- [Floquet's theorem](../../../../Analysis/ordinary-differential-equations/periodic-linear-systems-and-floquet-theory/floquet-s-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Discrete-age cell-cycle model with periodic phase-specific kill
2. Long-run growth rate of a periodically treated population as a function of the dosing period
3. Resonance condition and its consequences for selectivity

## Sources

- [Z. Agur, R. Arnon and B. Schechter, *Reduction of cytotoxicity to normal tissues by new regimens of cell-cycle phase-specific drugs*, Math. Biosci. 92 (1988), 1-15](https://doi.org/10.1016/0025-5564(88)90002-8)
