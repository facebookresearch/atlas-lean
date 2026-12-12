# Proving non-termination via safety and over-approximation

For a loop $\mathbf{while}\, B\, \mathbf{do}\, C$ whose body $C$ is total on $B$ (cannot block or fault), proving non-termination reduces to a *safety* problem: finding a nonempty reachable state set $G$ such that the loop never reaches the exit condition $\neg B$ from any state in $G$.

Let $R_C \subseteq S \times S$ be the transition relation of the loop body $C$ and let $\mathrm{Reach}$ be the set of states reachable at the loop header. Suppose there exists a set $G \subseteq S$ satisfying:

1. **Reachable non-emptiness**: $G \cap \mathrm{Reach} \neq \emptyset$;
2. **Safety (exit unreachability)**: $G \subseteq B$ and every $R_C$-successor of a state in $G$ remains in $G$ (i.e., $G$ is a closed recurrent set for the loop);
3. **Progress (totality on $G$)**: every state $s \in G$ has at least one $R_C$-successor.

Then every execution entering $G$ diverges. In particular, *over-approximate* safety provers can certify non-termination directly: if an over-approximate invariant $I$ proves that an instrumented loop starting from a single witness state $s_0 \in \mathrm{Reach}$ (or closed subset $G$) never violates $B$, then the concrete loop is guaranteed not to terminate from $s_0$.

## Depends on

- [Recurrent sets for non-termination](recurrent-sets-for-nontermination.md)

## Proof depends on

- [Recurrent sets for non-termination](recurrent-sets-for-nontermination.md)

## Sources

- A. Gupta, T. A. Henzinger, R. Majumdar, A. Rybalchenko and R.-G. Xu, "Proving Non-Termination", *Proceedings of POPL 2008*, ACM, 2008, pp. 147–158, [DOI 10.1145/1328438.1328459](https://doi.org/10.1145/1328438.1328459), Theorem 1.
- D. Larraz, K. Nimkar, A. Oliveras, E. Rodríguez-Carbonell and A. Rubio, "Proving Non-Termination Using Max-SMT", *Proceedings of CAV 2014*, LNCS 8559, Springer, 2014, pp. 779–796, [DOI 10.1007/978-3-319-08867-9_52](https://doi.org/10.1007/978-3-319-08867-9_52), Sections 2–3.
- J. Leike and M. Heizmann, "Geometric Nontermination Arguments", *Proceedings of TACAS 2018*, LNCS 10806, Springer, 2018, pp. 266–283, [DOI 10.1007/978-3-319-89963-3_16](https://doi.org/10.1007/978-3-319-89963-3_16), Section 3.
