# Reweighted Empirical

Pathwise reweighted empirical measure at time `t`: each living cell `a` contributes its current
position with weight `2 ^ (-a.length)`, i.e. each observed cell is weighted by `2 ^ (-m)` for its
number `m` of recorded divisions.
