# The canonical map from a ring to its perfect closure

Let $R$ be a commutative ring with identity of prime characteristic $p$. Write $[n,a]$ for the class of $a\in R$ in the $n$th copy of $R$ in its direct limit under Frobenius. The **canonical homomorphism** to the perfect closure is the unital ring map

$$
 \iota:R\longrightarrow R^{\mathrm{pf}},\qquad a\longmapsto[0,a].
$$

Its definition uses the initial stage, not a choice of a root or an assumption that $R$ is reduced.

## Sources

- A. Bertapelle and C. D. González-Avilés, [*On the perfection of schemes*](https://arxiv.org/pdf/1611.02060v1), arXiv:1611.02060v1 (7 November 2016), §4, the paragraph following (4.7), p. 12, identifying the map out of stage zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PerfectClosure.of](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PerfectClosure.lean#L385 "PerfectClosure.of").
