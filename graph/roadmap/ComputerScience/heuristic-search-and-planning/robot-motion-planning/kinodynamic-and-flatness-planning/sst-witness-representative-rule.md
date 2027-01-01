# SST witness representative update

In an SST tree, each vertex has a state in $X\subseteq\mathbb R^d$, where $d\ge 1$, and a real cost $c(v)$ for the path from the root to that vertex. Fix a pruning radius $\delta_s>0$. A witness is a stored state with a designated tree vertex as its representative. Initially the sole witness is the root state and its representative is the root vertex. The active vertices are precisely the current representatives. For a candidate vertex presented for admission, choose a witness nearest to its state in Euclidean distance, breaking ties arbitrarily. If that distance exceeds $\delta_s$, keep all existing witnesses and create a witness at the candidate state with the candidate as its representative. Otherwise, admit the candidate exactly when its cost is strictly lower than that of the chosen witness's current representative. Upon admission it becomes that witness's representative, and the former representative ceases to be active even if it remains in the tree. If the candidate's cost is not strictly lower, reject it: it is not added to the tree, and the witnesses and representatives remain unchanged.

## Depends on

None.

## Proof depends on

None.

## Sources

- Y. Li, Z. Littlefield, and K. E. Bekris, "Asymptotically Optimal Sampling-Based Kinodynamic Planning", International Journal of Robotics Research 35(5) (2016), 528–564, doi:10.1177/0278364915614386, arXiv:1407.2896v5, Algorithms 5, 7, and 8 and the accompanying pruning discussion.
