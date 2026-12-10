# Cause

The cause repertoire of the state `y` of the next-slice nodes `Y` over the past variables `X`
(Albantakis et al. 2019, Eq. (4)): its value at the past state `x` of `X` is
`causeWeight q r K X Y y x` (the product, over the nodes `i` in `Y`, of the single-node cause
repertoires `causeNode q r K X i (y i) x`) divided by the sum of `causeWeight q r K X Y y z` over
all states `z` of `X`; when that sum is 0, the value is 0.
