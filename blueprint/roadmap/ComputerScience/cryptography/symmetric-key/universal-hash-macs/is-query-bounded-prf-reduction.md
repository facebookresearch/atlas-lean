# `B_F` makes at most `Q + 1` queries

For every forger, the PRF adversary makes one
oracle query per answered tagging query. If the forger returns a candidate within budget,
one further query checks it; if it requests another tag after the tape is exhausted, the
reduction returns `false` without that check. The query count is the only cost the framework
measures: `OracleComp` has no running time, so Boneh and Shoup's requirement that the
reduction be an elementary wrapper is rendered by this bound and the form of the reduction.
