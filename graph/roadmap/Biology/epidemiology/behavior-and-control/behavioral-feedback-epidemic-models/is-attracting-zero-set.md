# Global asymptotic stability in the sense of the source's Definition 6

For a revision
protocol `T` and the Lyapunov function `L = D.lyapunov S` of a storage function `S`, a set `E` of
states `(I, R, x, q)` such that

* (GASa) at every state with `I > 0` and `x` in the simplex, `L` vanishes exactly on `E`;
* (GASb) every solution of the closed loop with `I(0) > 0` has a cluster point in `E` as `t → ∞`;
* (GASc) every cluster point as `t → ∞` of such a solution lies in `E`.

Unlike the standard notion of global asymptotic stability, it has no Lyapunov-stability clause.

## Sources

- N. C. Martins, J. Certório and R. J. La, *Epidemic population games and evolutionary dynamics*, Automatica 153 (2023), 111016; arXiv:2201.10529, Definition 6, stated there for the state space (15) in the variables `(𝓑 I, 𝓑 R, x, q)` and for the accumulation points of `{𝒴(t) | t ≥ 0}`. Reading these as the cluster points of `𝒴(t)` as `t → ∞`, and using the variables `(I, R, x, q)` on all states with `I > 0`, is not stated in the cited source.
