# On a compact space an equicontinuous family converges uniformly if and only if it converges pointwise

Let $X$ be a compact topological space, $\alpha$ a uniform space, $\iota$ an index set, $F : \iota \to (X \to \alpha)$ a family of functions, $\mathcal F$ a filter on $\iota$ and $f : X \to \alpha$. Suppose the family is [equicontinuous](../../../uniform-spaces/equicontinuity.md): for every $x_0 \in X$ and every entourage $U$ of $\alpha$ there is a neighbourhood $V$ of $x_0$ with $(F_i(x_0), F_i(x)) \in U$ for all $x \in V$ and all $i$. Then $F_i$ tends to $f$ uniformly along $\mathcal F$, that is, for every entourage $U$ the set of $i$ with $(f(x), F_i(x)) \in U$ for all $x \in X$ belongs to $\mathcal F$, if and only if $F_i$ tends to $f$ pointwise along $\mathcal F$, that is, $F_i(x) \to f(x)$ along $\mathcal F$ for every $x \in X$.

Uniform convergence always implies pointwise convergence; the content is the converse. No continuity of $f$, completeness of $\alpha$ or separation property is assumed. For a sequence of real functions on a compact metric space that share one Lipschitz constant, take $\iota = \mathbb N$ with the filter of cofinite sets: such a sequence is equicontinuous, so pointwise convergence makes it converge uniformly.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the statement: `Equicontinuous.tendsto_uniformFun_iff_pi`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Ascoli.lean#L164-L170.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for equicontinuity of a family: `EquicontinuousAt` and `Equicontinuous`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/UniformSpace/Equicontinuity.lean#L97-L120.
