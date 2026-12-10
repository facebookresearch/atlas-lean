# Population

Kingman's coalescent in one population, recording weighted path lengths. `some t` is a
finite branch of remaining length `t`; `none` is the ancestral population, run until only
one lineage remains. The holding time is exponential of rate `bs.length.choose 2`, and the
merged pair is independently uniform. A budget of `n` suffices for any forest of at most `n`
lineages, since each merger removes one lineage.
