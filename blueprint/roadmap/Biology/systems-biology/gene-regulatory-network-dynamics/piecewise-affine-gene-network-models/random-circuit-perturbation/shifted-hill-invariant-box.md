# Shifted Hill circuit model and its invariant box

For a circuit on finitely many
genes with regulator sets `R i`, basal rates `g i > 0`, degradation rates `k i > 0`,
and per-link thresholds `x0 j i > 0`, Hill coefficients `n j i ≥ 1` and fold changes
`lam j i ≥ 0`: each shifted Hill function satisfies `H^S(0) = 1`, tends to its fold
change at infinity, and is monotone on `[0, ∞)` (increasing for activation,
decreasing for inhibition); on the nonnegative quadrant each gene's production rate
lies between `m i` and `G i`, and `G i` is the least upper bound of its production
rates. Here maximal production means a saturation supremum, which need not be
attained at finite concentrations. This sharpness is coordinatewise and does not
require a concentration vector simultaneously maximizing every gene's production.
Moreover, for forward solutions on `[0, ∞)`:
the box `B = ∏ i, [m i / k i, G i / k i]` is forward invariant; `B` attracts every
trajectory from the nonnegative quadrant exponentially, coordinatewise with rate
`k i`; and every equilibrium in the nonnegative quadrant lies in `B`, with at least
one equilibrium existing in `B`.

Solutions are curves with the circuit field as derivative within `[0, ∞)` at every
`t ≥ 0`, one-sided at `0`; equilibria are zeros of the circuit field. The toggle
switch is the two-gene circuit with both links inhibitory. The invariance, attraction
and equilibrium claims are the page's own comparison and fixed-point argument; the
source defines the model and makes no claim about invariant or attracting regions.

## Sources

- B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic, "Interrogating the topological robustness of gene regulatory circuits by randomization", PLoS Computational Biology 13(3) (2017) e1005456, Methods (Equations (1)-(2), parameter randomization, the half-functional rule) and Results, "RACIPE as an unbiased method to predict robust gene states for a gene circuit", https://doi.org/10.1371/journal.pcbi.1005456 (PMC5391964).
