# Relabeling from counters

Gives each read or write of a locked schedule the current
value of its transaction's counter in `c` as identifier, then increments that counter; lock
requests and releases are kept and leave the counters unchanged.
