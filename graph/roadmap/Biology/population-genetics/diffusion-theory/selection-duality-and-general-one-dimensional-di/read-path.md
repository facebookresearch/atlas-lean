# Read Path

The configuration at time `t` read from `x`: the channels of the first `m` events of the
stream are applied to `x` in stream order, where `m` is the number of events at times at most `t`,
and `m = 0` when there are infinitely many. For a stream with strictly increasing positive times
and finitely many events in every bounded time interval, these are exactly the events in
`(0, t]`.
