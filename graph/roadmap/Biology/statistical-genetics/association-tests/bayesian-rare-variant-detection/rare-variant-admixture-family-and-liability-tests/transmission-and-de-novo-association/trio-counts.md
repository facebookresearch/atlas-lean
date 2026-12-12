# Trio Counts

`trioCounts s = ![((!s 0) && (!s 1) && childCarrier s).toNat,
(s 0 && s 2).toNat + (s 1 && s 3).toNat,
(s 0 && (!s 2)).toNat + (s 1 && (!s 3)).toNat]`: the de novo count, `1` when neither parent is a
carrier and the child is; the number of carrier parents that transmit; and the number of carrier
parents that do not transmit.
