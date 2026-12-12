# Population Path

The birth–death–mutation population path started at `n` and driven by the steps `ξ`: the
path holds each state for the current step's clock divided by the state's total event rate
(divided by `1` when that rate is `0`), then moves to the image of the state under the step's
map, and the next step follows. At and after explosion the path takes the initial state `n`;
the theorem also asserts almost-sure nonexplosion.
