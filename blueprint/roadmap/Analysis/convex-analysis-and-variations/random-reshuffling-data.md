# Random reshuffling output data

For `n` labels, dimension `d` and `T` epochs, this record
packages a scalar objective, an epoch trace function on prescribed starts and permutations,
and a probability mass function on triples of order histories, epoch starts (including the
final point), and within-epoch prefix traces. The fields impose no equations on these data.
