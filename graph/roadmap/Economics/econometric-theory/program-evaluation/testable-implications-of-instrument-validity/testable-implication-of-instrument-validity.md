# The testable implication of instrument validity

**Theorem.** Under IV validity in the [local average treatment effect model](instrument-validity-in-the-late-model.md), for every Borel set $B \subseteq \mathcal{Y}$,

$$
P(B, 1) - Q(B, 1) = \Pr(Y_1 \in B,\ D(1) > D(0)), \qquad Q(B, 0) - P(B, 0) = \Pr(Y_0 \in B,\ D(1) > D(0)).
$$

In particular

$$
P(B, 1) - Q(B, 1) \ge 0, \qquad Q(B, 0) - P(B, 0) \ge 0 \qquad \text{for every Borel } B \subseteq \mathcal{Y}. \qquad (1.1)
$$

**Proof.** On $\{Z = 1\}$ the observables are $D = D(1)$ and $Y = Y(1, D(1))$, so

$$
\{Y \in B,\ D = 1,\ Z = 1\} = \{Y(1, 1) \in B,\ D(1) = 1,\ Z = 1\},
$$

which by exclusion equals $\{Y_1 \in B, D(1) = 1, Z = 1\}$ up to a null event. Random assignment makes $(Y_1, D(1))$ independent of $Z$, so $P(B, 1) = \Pr(Y_1 \in B, D(1) = 1)$. In the same way

$$
Q(B, 1) = \Pr(Y_1 \in B,\ D(0) = 1), \quad P(B, 0) = \Pr(Y_0 \in B,\ D(1) = 0), \quad Q(B, 0) = \Pr(Y_0 \in B,\ D(0) = 0).
$$

By monotonicity $\{D(0) = 1\} \subseteq \{D(1) = 1\}$ and $\{D(1) = 0\} \subseteq \{D(0) = 0\}$ up to null events, and in both cases the difference of the two events is $\{D(1) = 1, D(0) = 0\} = \{D(1) > D(0)\}$. Subtracting gives the two identities, whose right-hand sides are nonnegative.

The right-hand sides are the joint probabilities of the compliers' potential outcomes, so (1.1) says that the compliers' outcome distributions, which are identified under IV validity, are nonnegative measures.

## Depends on

- [Instrument validity in the local average treatment effect model](instrument-validity-in-the-late-model.md)

## Proof depends on

No page prerequisites beyond those under Depends on: the proof is the event computation on this page.

## Sources

- T. Kitagawa, "A test for instrument validity", *Econometrica* 83(5):2043–2063, 2015, <https://doi.org/10.3982/ECTA11974>: Section 1, the identities the source attributes to Imbens and Rubin (1997), inequalities (1.1), and footnote 3.
