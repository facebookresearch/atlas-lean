# Backward message

For lineage data $D$, state frequencies `freq`, a trajectory chain $c$
and an epoch $i$, $b_i$ = `forwardVec` of the initial weights and the step weights at step $i$:
the recursion runs backward in time, from the present (epoch $0$) to epoch $i$. The source's
$b_i$ runs the same recursion from $1$ instead of `init`, with $P(X_j = z \mid X_{j+1} = y, s)$
in place of `trans j z y`.

## Sources

- A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text, Section 1.3, Eqs. (1)–(2) (the backward recursion for $b_i$).
