# Bounded range of a continuous periodic map

Let $(X,d)$ be a pseudometric space and let $f : \mathbb R \to X$ be continuous. Suppose that $T \in \mathbb R$ is nonzero and that $f(t+T) = f(t)$ for every $t \in \mathbb R$. Then the range of $f$ is bounded: there exists $C \in \mathbb R$ such that $d(f(s),f(t)) \le C$ for all $s,t \in \mathbb R$.

## Sources

- Mathlib, [`Function.Periodic.isBounded_of_continuous`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Instances/Real/Lemmas.lean#L138-L140 "Function.Periodic.isBounded_of_continuous"); for boundedness in terms of distances, [`Metric.isBounded_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L625-L628 "Metric.isBounded_iff").
