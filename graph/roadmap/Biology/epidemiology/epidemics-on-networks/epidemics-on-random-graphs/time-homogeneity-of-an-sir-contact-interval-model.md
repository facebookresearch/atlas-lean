# Time homogeneity of an SIR contact-interval model

A stochastic version of the [SIR epidemic from importation times, recovery periods and infectious contact intervals](sir-epidemic-from-infectious-contact-intervals.md), in which the importation time vector $t^0$, the recovery period vector $r = (r_1, \dots, r_n)$ and the infectious contact interval matrix $\tau = [\tau_{ij}]$ are random, is **time-homogeneous** if

1. the distribution of $r$ does not depend on $t^0$, on $\tau$ or on the history of the epidemic, and
2. the distribution of $\tau$ does not depend on $t^0$ or on the history of the epidemic.

The distribution functions $F(r)$ of the recovery periods and $F(\tau \mid r)$ of the infectious contact intervals are then specified before the epidemic starts.

## Depends on

- [SIR epidemic from importation times, recovery periods and infectious contact intervals](sir-epidemic-from-infectious-contact-intervals.md)

## Proof depends on

None.

## Sources

- E. Kenah and J. M. Robins, Second look at the spread of epidemics on networks, Phys. Rev. E 76 (2007), 036113, <https://doi.org/10.1103/PhysRevE.76.036113>; preprint <https://arxiv.org/abs/q-bio/0610057>, Appendix, Section A.3 (the two time-homogeneity assumptions).
