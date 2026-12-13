# Minimal dispute wheel

A dispute wheel $u_0, \dots, u_{k-1}$ with spokes $Q_i$ and rims
$R_i$ (indices modulo $k$) of a stable paths problem, with $\lambda^{u}$ the ranking at node $u$, is
minimal if for each $i$ either the path $R_i R_{i+1} Q_{i+2}$ is not permitted at $u_i$ or
$\lambda^{u_i}(R_i R_{i+1} Q_{i+2}) \le \lambda^{u_i}(R_i Q_{i+1})$.

## Sources

- T. G. Griffin, F. B. Shepherd and G. Wilfong, "The Stable Paths Problem and Interdomain Routing", IEEE/ACM Transactions on Networking 10(2) (2002), 232–243; numbering of the authors' version on F. B. Shepherd's homepage (the version read): §V.C.
