# Exploration with optimal planning profiles

Fix $\varepsilon,\delta\in(0,1]$. For each integer $d>2$ put $H=d+2$. There is a family of $2^d$ deterministic factored Markov decision processes with a common reward law. Given the family, a model-based learner finds a policy within $\varepsilon$ of optimal with probability at least $1-\delta$ on every member. The number of trajectories is polynomial in $H$, $1/\varepsilon$ and $\log(1/\delta)$. In contrast, let a learner see states only through the family's optimal action values and one greedy policy per member, chosen by a fixed tie rule that sees only the vector of action values. For each such learner with a trajectory budget of $o(2^H)$, every sufficiently large $H$ has a member on which its policy loses more than $1/2$ in value with probability at least $1/3$.

## Idea

A path is a sequence of signs. The final state marks each wrong sign separately, but every candidate assigns the same final action value to all unsuccessful paths. The profiles reveal whether the whole path was right, not which signs were wrong.

## Statements

- [Exponential separation between model-based and model-free exploration](exponential-exploration-gap.md)
- [Model-free access through function profiles](model-free-access.md)
- [Optimal planning class](optimal-planning-class.md)
- [Factored decision processes with a planted path](planted-path-family.md)
- [The two planted-path families give identical profiles](identical-profiles.md)
- [Sample bound for known transition structure and reward](factored-transition-pac-bound.md)

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §3, Definition 1 and Theorem 2, and Appendix C.2.
