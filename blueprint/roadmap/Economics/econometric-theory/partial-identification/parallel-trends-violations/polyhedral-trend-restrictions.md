# Polyhedral trend restrictions

A [trend restriction](event-study-decomposition.md) $\Delta \subseteq \mathbb{R}^{\underline T + \bar T}$ is *polyhedral* if

$$
\Delta = \{\delta \in \mathbb{R}^{\underline T + \bar T} : A\delta \le d\}
$$

for a known matrix $A$ with $\underline T + \bar T$ columns and a known vector $d$ with one entry per row of $A$, the inequality holding entrywise. The column blocks of $A$ that multiply $\delta_{\mathrm{pre}}$ and $\delta_{\mathrm{post}}$ are written $A_{(\cdot,\mathrm{pre})}$ and $A_{(\cdot,\mathrm{post})}$.

The [standard restriction classes](trend-restriction-classes.md) combine by intersection: for $M \ge 0$ and $\bar M \ge 0$,

$$
\Delta^{\mathrm{SDPB}}(M) = \Delta^{\mathrm{SD}}(M) \cap \Delta^{\mathrm{PB}}, \qquad \Delta^{\mathrm{SDI}}(M) = \Delta^{\mathrm{SD}}(M) \cap \Delta^{\mathrm{I}}, \qquad \Delta^{\mathrm{RMI}}(\bar M) = \Delta^{\mathrm{RM}}(\bar M) \cap \Delta^{\mathrm{I}}.
$$

## Depends on

- [Event-study causal decomposition and its identified set](event-study-decomposition.md)
- [Relative-magnitude, smoothness and sign restrictions on differential trends](trend-restriction-classes.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 2.4.6, last paragraph (the classes $\Delta^{\mathrm{SDPB}}$, $\Delta^{\mathrm{SDI}}$, $\Delta^{\mathrm{RMI}}$), and Section 2.4.7, Definition 1 (polyhedral restriction).
