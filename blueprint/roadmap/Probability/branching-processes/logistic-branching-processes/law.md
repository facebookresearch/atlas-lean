# Law

The **law of the jump–hold chain** with jump rates `κ` and initial law `ν` on a countable
space with measurable singletons: the initial state has law `ν`, and the steps are independent of
it and i.i.d., the `k`-th step being a random map that sends each state `x` to an independent draw
from `jumpPMF κ x` and an independent exponential clock of rate `1` (`JumpHold.inputMeasure`).
