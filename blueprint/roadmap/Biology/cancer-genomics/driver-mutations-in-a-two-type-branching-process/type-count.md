# Number of lineages in type `l` at time `t`

`N_l(t) = #{n < N : τ'_l ≤ t < τ'_{l+1}}`, the
type-`l` population of the homeostatic phase: a lineage is in type `l` from its arrival in type `l`
until it mutates into type `l + 1`. In `IsNeutralPhase` it is meaningful for `l ≤ k`.

## Sources

- R. Zhang, I. Bozic, *Bulletin of Mathematical Biology* 86(12) (2024), 142, Appendix A.2, Equation (A5), and Appendix A.3.
