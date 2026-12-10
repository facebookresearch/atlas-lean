# Window lloyd update

For a family of valid windows, the centroid update gives simplex centers in occupied
clusters and minimizes cost at fixed assignment. Any nearest reassignment to those centers then
has at most the updated cost. This is a descent statement, not global optimality of Lloyd's run.
