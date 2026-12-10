# Run MACVerification

Runs a verification forger's oracle tree against the MAC `S` under key `k`, starting from a
given list of message–tag pairs and a given success flag. A signing query `m` is answered by a
fresh tag `t ← S.tag k m`, and `(m, t)` is added to the list; a verification query `(m, t)` is
answered by `S.verify k m t`, and sets the flag when it accepts and `(m, t)` is not in the list.
The flag is never reset, and the run outputs it.
