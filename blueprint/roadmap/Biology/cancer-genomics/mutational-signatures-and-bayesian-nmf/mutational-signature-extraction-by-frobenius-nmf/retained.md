# Retained ranks for signature selection

Rank `k.val + 1` is retained when every step from
rank two through it has a defined,
high correlation and a steep error decrease from the preceding rank. The predicates `high`
and `steep` supply the qualitative criteria; requiring a consecutive prefix is a
formalization choice. Rank one is never retained: for a rank index $k$, standing for rank
$\mathrm{k.val} + 1$, the definition requires $0 < \mathrm{k.val}$.
