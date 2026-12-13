# Gate Count

Count gates of a schedule, charging one per rotation (even by zero), mask, and product,
and `t.card - 1` binary additions for a sum. Wire reads are free; a shared producer is
charged once, not once per wire read.
