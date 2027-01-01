# Completeness of a quotient by a submodule

Let $R$ be a ring and let $M$ be a left $R$-module whose additive group is a
complete seminormed abelian group. For any submodule $N\subseteq M$, the quotient
$M/N$ is complete for the pseudometric induced by the quotient seminorm

$$
\|x+N\|=\inf_{y\in x+N}\|y\|.
$$

No closedness assumption on $N$ is needed for completeness.

## Sources

- Mathlib, [`Submodule.Quotient.completeSpace`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Quotient.lean#L436 "Submodule.Quotient.completeSpace").
