# Reference state of a weighted dynamic forest

Over a monoid, the reference state records a forest with preferences, a natural-number counter
and a weight for every handle. Their defaults are the empty forest and preferences, zero and
the constant identity function. The record permits other field values: it does not assert that
the counter is fresh or that roots have identity weight. Those properties hold under the
representation conditions.
