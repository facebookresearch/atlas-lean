# Alignment of two RNA secondary structures

A finite set $\mathcal A$ of matched pairs
$(p, p')$ with $p \in P_A$ and $p' \in P_B$ is an alignment when it is one-to-one (every base
pair of either structure is matched at most once) and any two distinct matched pairs $(p, p')$
and $(q, q')$ are related in the same way in both structures: $q$ encloses $p$ and $q'$
encloses $p'$, or $p$ encloses $q$ and $p'$ encloses $q'$, or $p \lt _J q$ and $p' \lt _J q'$, or
$q \lt _J p$ and $q' \lt _J p'$.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Preliminaries and definitions" (the relation $\mathcal A$).
