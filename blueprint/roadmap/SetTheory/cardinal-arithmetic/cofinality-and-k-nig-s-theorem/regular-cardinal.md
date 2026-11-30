# Regular cardinal

An infinite cardinal $\kappa$ is *regular* if its cofinality is $\kappa$, that is, $\kappa$ is not the supremum of fewer than $\kappa$ smaller ordinals; an infinite cardinal that is not regular is *singular*. Here $\kappa$ is identified with its initial ordinal, the least ordinal of cardinality $\kappa$. Mathlib defines: a cardinal $c$ is regular when $\aleph_0 \le c$ and $c \le \operatorname{cof}(\operatorname{ord} c)$, where $\operatorname{ord} c$ is the least ordinal of cardinality $c$ and $\operatorname{cof}$ is its cofinality as a cardinal. Since $\operatorname{cof}(\operatorname{ord} c) \le c$ always holds, this says $\operatorname{cof}(\operatorname{ord} c) = c$. Finite cardinals are not regular in this sense.

## Sources

- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §14, Definition 114 c) (regular and singular limit ordinals) and Lemma 115 b) (ℵ₀ is regular). <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for regular cardinals: `Cardinal.IsRegular`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Regular.lean#L38-L44.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the bound cof(ord c) ≤ c: `Cardinal.cof_ord_le`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Cofinality/Ordinal.lean#L78.
