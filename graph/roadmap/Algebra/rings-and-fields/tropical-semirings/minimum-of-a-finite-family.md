# A finite tropical sum is the minimum of the family

Let $A$ be a linearly ordered set with greatest element $\top$, let $J$ be any index set, and let $S\subseteq J$ be finite. For $f:J\to A$, write $m_S(f)$ for the minimum of the $f(i)$ with $i\in S$ if $S$ is nonempty, and set $m_\varnothing(f)=\top$. Writing $\tau$ for passage into the min-tropical copy,

$$\tau(m_S(f))=\bigoplus_{i\in S}\tau(f(i)).$$

In particular the empty sum uses tropical zero. No addition or order completeness on $A$ is needed beyond the stated linear order with top.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, pp. 1–2 (minimum and its identity), and §2, p. 4 (finite minima in polynomial evaluation), for the real min-plus model. The pinned formula includes the empty indexing set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.Finset.trop_inf](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/BigOperators.lean#L95 "MinTropical.Finset.trop_inf").
