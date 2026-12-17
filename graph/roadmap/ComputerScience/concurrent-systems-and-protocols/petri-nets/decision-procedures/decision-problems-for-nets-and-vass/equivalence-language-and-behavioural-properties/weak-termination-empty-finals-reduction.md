# Accordance with no final markings detects absence of a weakly terminating controller

For any open net $N$, let $N_{\varnothing}$ be obtained by changing only its set of final markings to $\varnothing$. Then $N_{\varnothing}$ accords with $N$ for weak termination if and only if $N$ has no controller for weak termination.

Here an open net is a finite unweighted place/transition Petri net with an initial marking, a set of final markings, and a partition of its places into internal, input, and output places. Input places have no incoming arcs, output places have no outgoing arcs, and both kinds of interface places have zero tokens in the initial marking and every final marking. The input and output sets are either both empty or both nonempty.

Two open nets can form a closed composition when each one's input places are exactly the other's output places and their only common nodes are these matched places. The closed composition takes the union of the places, transitions, and arcs, merging the matched places. Its initial marking is the sum of the component initial markings, and its final markings are all sums of one final marking from each component, extending each component marking by zero on missing places. An open net is a controller of another for weak termination if they can form this closed composition and a final marking is reachable from every marking reachable from the composite initial marking. Reachability allows a firing sequence of length zero. For open nets with identical input sets and identical output sets, the first accords with the second for weak termination when every controller of the second for weak termination is also a controller of the first.

## Depends on

- [Place/transition Petri nets](../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance for open systems with unbounded message queues", Information Processing Letters 114(12), 663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 5, proof of Theorem 23, p. 7; Definitions 3–4 and 6–8 for the conventions.
