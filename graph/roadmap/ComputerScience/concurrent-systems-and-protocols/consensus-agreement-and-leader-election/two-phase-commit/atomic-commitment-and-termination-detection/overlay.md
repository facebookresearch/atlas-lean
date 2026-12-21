# Overlay

The overlay protocol on the network with reverse edges: each process starts in an initial
underlying state with zero deficit and no parent, and its transition is `step`, keeping only the
messages addressed to network neighbours. The filter totalizes the transition on arbitrary local
states and inputs; `terminationDetection_guarantee` states that on reachable configurations it
discards nothing.
