# Run With Queue

Run indexed Dijkstra on a directed adjacency graph with vertex set `Fin n`, source `source`,
and nonnegative endpoint weights `weight`. Insert each vertex once, using key zero for the source
and infinity for the other vertices. Take `n` rounds: extract a minimum, mark it settled, and scan
its outgoing adjacency entries in order. A finite key `d` at `u` causes a strict decrease for an
unsettled neighbor `v` precisely if `d + weight u v` beats its table entry. Infinite keys are still
extracted and their lists scanned, but do not cause any decreases. The counts stop before the
final copy of the tentative distances into `Result.distance`. Returns `none` if a queue call
fails, rather than treating a failed call as a completed run.
