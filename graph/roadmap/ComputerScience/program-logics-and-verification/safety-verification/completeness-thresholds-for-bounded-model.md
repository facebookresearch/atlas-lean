# Completeness thresholds for bounded model checking

Fix a labelled transition system with finitely many states, a set $I$ of initial states and a valuation of the atoms at each state. Its diameter $d$ is the least natural number such that every path of $d+1$ transitions can be replaced by one of at most $d$ transitions with the same endpoints, regardless of labels.

For every CTL state formula $\varphi$, some state in $I$ satisfies $\mathbf{EF}\,\varphi$ (that is, a state satisfying $\varphi$ is reachable from $I$) if and only if, for some natural number $k \le d$, a path of exactly $k$ transitions starts in $I$ and ends at a state satisfying $\varphi$. Length zero is allowed. Thus if all these bounded checks fail, no state satisfying $\varphi$ is reachable from $I$. Both sides are false when $I$ is empty.

A finite Kripke structure with an atomic target $p$ is the special case with a single transition label and $\varphi = p$. The general form is proved here.

## Sources

- [A. Biere, A. Cimatti, E. Clarke and Y. Zhu, *Symbolic Model Checking without BDDs* (TACAS 1999, Definition 19 and Theorem 20)](<https://fmv.jku.at/papers/BiereCimattiClarkeZhu-TACAS99.pdf>) (not read; unverified). This credit is for the atomic case on finite Kripke structures only.
