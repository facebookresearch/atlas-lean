# Bottleneck Path Linear

Deterministic selection by lower-median deletion and contraction. On in-range inputs,
return an optimal source-to-target path and its bottleneck, or no path if disconnected.
For a coincident pair the path is a singleton with bottleneck `⊥`. The cost counts the
selector's structural events (including lexicographic key comparisons), edge-list passes,
adjacency and remapping slot initializations, adjacency operations, worklist steps and path
recovery. It charges the label and parent slots for the final path traversal, but not their
initialization in the component forests of the recursive rounds. It does not measure elapsed
time or heap allocations.
