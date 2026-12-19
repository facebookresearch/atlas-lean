# Strzalecki temporal resolution and ambiguity models

Among recursive ambiguity-averse preferences, recursive maxmin expected utility is the one indifferent to when uncertainty resolves, while multiplier, smooth and other variational forms generally care about timing, so timing attitudes discriminate among ambiguity models.

**Setting.** Consider recursive preferences over consumption plans adapted to a filtration on a finite state space, with discount factor $\beta\in(0,1)$. Information structures differ only in when the same payoff-relevant uncertainty is revealed. Within the recursive variational class each conditional preference has the form $\min_{p}\{\mathbb{E}_p[\cdot]+c_t(p)\}$; it is maxmin when $c_t$ takes only the values $0$ and $\infty$.

**Theorem (Strzalecki 2013).** For the paper's families of discounted uncertainty-averse preferences, indifference to the timing of resolution holds if and only if the one-step functional is maxmin expected utility (including ordinary expected utility). A concave one-step functional, in particular a variational one, weakly prefers earlier resolution. A variational functional that is not maxmin has a strict preference for earlier resolution in some comparison, not necessarily in every comparison. A multiplier or smooth specification can be neutral in degenerate cases where it reduces to expected utility.

## Expansion

- Express timing neutrality as invariance of the recursive value under refining the filtration.
- Show maxmin preferences with rectangular priors are invariant, using that minimization commutes with recursive conditioning.
- Show a variational index with intermediate values produces a strictly positive value of early information, as in the multiplier case.

## Depends on

- [Maccheroni–Marinacci–Rustichini dynamic variational preferences](dynamic-variational-preferences.md)
- [Klibanoff–Marinacci–Mukerji recursive smooth ambiguity](recursive-smooth-ambiguity.md)
- [Hansen–Sargent multiplier and constraint robust control equivalence](multiplier-constraint-equivalence.md)

## Proof depends on

- [Maccheroni–Marinacci–Rustichini dynamic variational preferences](dynamic-variational-preferences.md)
- [Hansen–Sargent multiplier and constraint robust control equivalence](multiplier-constraint-equivalence.md)

## Sources

- [Strzalecki, Temporal Resolution of Uncertainty and Recursive Models of Ambiguity Aversion](https://doi.org/10.2139/ssrn.1703054)
