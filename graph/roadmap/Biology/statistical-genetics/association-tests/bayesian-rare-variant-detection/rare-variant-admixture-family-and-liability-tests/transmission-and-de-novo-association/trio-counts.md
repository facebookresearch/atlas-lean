# Trio Counts

Three counts of a trio state `s`: the de novo count `trioCounts s 0` is `1` if neither parent
is a carrier and `childCarrier s` holds, and `0` otherwise; the transmitted count
`trioCounts s 1` is the number of carrier parents that transmit (`s 0 && s 2`, `s 1 && s 3`);
the non-transmitted count `trioCounts s 2` is the number of carrier parents that do not transmit
(`s 0 && !s 2`, `s 1 && !s 3`).
