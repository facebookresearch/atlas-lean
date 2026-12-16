# Forward message

For lineage data $D$, state frequencies `freq`, a trajectory chain $c$,
$n + 1$ epochs and an epoch $i \le n$, $f_i$ = `backwardVec` of the step weights for the
$n - i$ steps from epoch $i$, ending with the mixed factor of epoch $n$: the recursion runs
forward in time, from the oldest epoch $n$ to epoch $i$. The source's $f_i$ runs the same
recursion with $P(X_j = y \mid X_{j+1} = z, s)$ in place of `trans j y z`, from
$f_{K-1}(y) = P(X_{K-1} = y \mid X_K = 0, s)$ instead of the mixed factor.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text, Section 1.3, Eqs. (4)–(5) (the forward recursion for $f_i$).
