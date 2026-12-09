# The fairness optimum is the optimal value of the slack system

For a task metric `d`
and a loss `L` on finite sets, `fairnessOpt d L` is the infimum of `expectedLoss L M` over the
feasible pairs `(M, t)` of the slack system for `d` (Dwork et al. (2012), Lemma 2.1). When there
is no feasible pair both sides are the totalization `0`.
