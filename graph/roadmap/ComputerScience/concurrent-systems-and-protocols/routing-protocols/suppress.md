# Suppressing an index of a dispute wheel

Let $u_0, \dots, u_{k+1}$ with spokes $Q_j$ and
rims $R_j$ (indices modulo $k + 2$) be a dispute wheel of a stable paths problem, and let $i$ be an
index such that the path $R_i R_{i+1} Q_{i+2}$ is permitted at $u_i$ and ranked at $u_i$ at least
as high as $Q_i$. Suppressing the index $i + 1$ gives the dispute wheel of size $k + 1$ whose
pivots are the pivots other than $u_{i+1}$, numbered cyclically from $u_{i+2}$ (the new index $m$
is the old index $i + 2 + m$, so $u_i$ is the last one), with the same spokes, and with the same
rims, except that $R_i$ and $R_{i+1}$ are replaced by the rim $R_i R_{i+1}$ from $u_i$ to $u_{i+2}$.

## Sources

- introduced here, for the suppression of T. G. Griffin, F. B. Shepherd and G. Wilfong, "The Stable Paths Problem and Interdomain Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243; numbering of the authors' version on F. B. Shepherd's homepage (the version read): §V.C, which is defined there for every index of a dispute wheel, with the remaining pivots in their order from $u_0$.
