# Retained Scores

For any finite list of real scores of length `n` and natural trim count `d`, retain
the first `max(n−d,0)` scores in stable order of increasing absolute value, then sort those
retained scores in increasing signed order. Ties at the cutoff favor the earlier entry.
