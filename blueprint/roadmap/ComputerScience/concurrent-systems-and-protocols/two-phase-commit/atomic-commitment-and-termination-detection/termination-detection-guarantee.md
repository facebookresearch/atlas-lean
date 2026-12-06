# Dijkstra–Scholten termination detection for diffusing computations

In a finite network
with a designated root, initially only the root is active, and a passive process cannot become
active or send a basic message without receiving one. The overlay retains the acknowledgement
of the engaging message, immediately acknowledges non-engaging messages, and detaches when
passive with zero outgoing deficit. Reachable configurations satisfy exact deficit accounting
and the rooted parent-tree invariant; the root's passive, zero-deficit test implies global
quiescence. In every reliable, fairly scheduled execution (`Protocol.IsAdmissible`), once the
underlying computation is passive and sends no more basic messages, the overlay eventually
drains: all deficits and parent obligations vanish, all channels empty, and the root detects
termination permanently. Finiteness, root-only initiation, reliable delivery, and fair local
steps are the standard diffusing-computation hypotheses; reverse communication edges carry
acknowledgements. Quiescence here includes both basic and acknowledgement messages.

E. W. Dijkstra and C. S. Scholten, “Termination Detection for Diffusing Computations”,
Information Processing Letters (1980); F. Mattern, “Algorithms for Distributed Termination
Detection”, Distributed Computing (1987).
