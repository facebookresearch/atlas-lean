# Gauge box integrals as limits of tagged sums

Let $I$ be a box in a finite real coordinate space and $f$ map that space to a real normed space $E$. Suppose a box-additive volume assigns each box $J$ a continuous real-linear map $v(J):E→F$ into a real normed space $F$. Relative to integration parameters $l$, $y∈F$ is an integral of $f$ on $I$ when the sums $∑_J v(J)(f(t_J))$ tend to $y$ along the tagged-partition filter for $l$ covering $I$; $t_J$ denotes the tag of $J$. The parameters choose a constant or tag-dependent mesh bound, whether each tag lies in its own closed box, and whether the gauge can depend on distortion (aspect ratio). The sum is over boxes in the tagged partition, not all subboxes at once.

## Idea

The volume can do more than multiply by a real number: it may turn values in one space into increments in another. The filter specifies which tagged sums must approximate the same answer.

## Statements

- [The integral relation for a chosen integration filter](the-integral-relation-for-a-chosen-integration-f.md) (`BoxIntegral.HasIntegral`)

## In Mathlib

- [Parameters controlling the filter on tagged partitions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/BoxIntegral/Partition/Filter.lean#L185 "BoxIntegral.IntegrationParams") (`Analysis/BoxIntegral/Partition/Filter`)
