# Maximal exchange allocations match at least a 1/(k−1) share

Let $k \ge 3$. In every exchange pool $V$, every $k$-maximal allocation $M'$ and every $k$-efficient allocation $M$ satisfy $|M'(V)| \ge |M(V)| / (k - 1)$.

The bound is tight even for individually rational allocations: there is a kidney exchange program in which every $k$-maximal, individually rational allocation matches at most a $1/(k-1)$ share of the number of pairs matched by a $k$-efficient allocation.

## Depends on

- [Kidney exchange pools, allocations and individual rationality](kidney-exchange-pools-allocations-and-individual-rationality.md)

## Proof depends on

None beyond the statement prerequisites: the source shows that every exchange of $M$ meets a pair matched by $M'$, since otherwise it could be added to $M'$, and counts the pairs that exchanges of size at most $k$ can attach to each exchange of $M'$; tightness comes from a hospital with $k$ pairs forming one internal exchange, each but one of which lies in a separate exchange of size $k$ of the efficient allocation.

## Sources

- Itai Ashlagi and Alvin E. Roth, "Free riding and participation in large scale, multi-hospital kidney exchange", Theoretical Economics 9 (2014), 817–863, Theorem 1 (Section 3) and its proof (Appendix A.2). <https://doi.org/10.3982/TE1357>
