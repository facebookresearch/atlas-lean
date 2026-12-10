# Frame length discipline (headline)

For the fixed-length token parser:
- a token list with no `start` at all is rejected;
- after any prefix, a final frame whose body has fewer or more than `l + r` bits is rejected;
- after any prefix, input that ends during a frame is rejected;
- after any prefix, a fresh `start` discards an unfinished frame and opens a new candidate,
  which alone decides acceptance, while the output keeps what was emitted before it.

Every clause is about the end of the stream: an earlier malformed frame is discarded at the
next `start` and does not make the stream rejected.
