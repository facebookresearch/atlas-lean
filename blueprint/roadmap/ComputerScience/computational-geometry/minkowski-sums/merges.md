# Merges

Merge two edge lists by comparing just their heads: take a head admitted by `Earlier`, or add
and consume both when `CoDirected` holds. When one input ends, copy the other. The relation does
not itself check that the whole inputs are sorted or nonzero.
