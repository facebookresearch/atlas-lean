# The adjacent Walsh-level kernel bound

For0<|a|<2n, $|F_{n−1}(a)|=|F_{n+1}(a)|≤t_n/n$. Both have value t_n at0. Their normalized difference $f_n=F_{n−1}/t_n−F_{n+1}/t_n$ has supremum norm2/n.

## Proof sketch

Use the Walsh generating polynomial and the Krawtchouk dual identity. At weight1 the difference is2/n. For odd weight2s+1, the dual coefficient is2(-1)^s binom(n−1,s); count subsets with one partial pair to bound its ratio by1/n. At even weight2s use the difference of adjacent binomial coefficients and subsets with zero/two partial pairs. Endpoints are handled by character complementation.

## Depends on

- [Walsh levels for Enflo’s construction](enflo-walsh-levels.md)

## Sources

- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Lemma4, printed p312; primary page image checked; elementary paired-subset proof of its bound.
