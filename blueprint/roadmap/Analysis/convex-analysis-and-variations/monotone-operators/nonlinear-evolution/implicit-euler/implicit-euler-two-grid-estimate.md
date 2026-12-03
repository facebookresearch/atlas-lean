# A quantitative estimate between two implicit Euler grids

If x∈D(A), a∈A(x), h,k>0 and i,j≥0, then ||u_i^h-u_j^k||≤||a|| sqrt((ih-jk)²+hk(i+j)).

## Proof sketch

Put R_(i,j)=(ih-jk)²+hk(i+j). Direct expansion gives R_(i,j)=$[k/(h+k)]$R_(i-1,j)+$[h/(h+k)]$R_(i,j-1). The boundary step bounds are at most ||a||sqrt(R_(i,0)) and ||a||sqrt(R_(0,j)). Induct on i+j, using the distance recurrence and concavity of the square root. This proves the displayed estimate for all grid sizes.

## Depends on

- [Implicit Euler iterates of a monotone resolvent](implicit-euler-monotone-iterates.md)

## Proof depends on

- [Contraction and step bounds for implicit Euler iterates](implicit-euler-step-and-initial-bounds.md)
- [The two-grid distance recurrence](implicit-euler-two-grid-recurrence.md)

## Sources

- Patrick L. Combettes, Monotone operator theory in convex optimization, Mathematical Programming170(2018),177–206, DOI10.1007/s10107-018-1303-3 — [source edition](https://doi.org/10.1007/s10107-018-1303-3), §1 equations(1.6)–(1.9), Theorems1.2–1.3, printed p.179; monotone/resolvent inputs to the explicit Euler deduction.
