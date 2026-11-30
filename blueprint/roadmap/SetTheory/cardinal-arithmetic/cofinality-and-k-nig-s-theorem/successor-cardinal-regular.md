# Successor cardinals are regular

For every infinite cardinal $\kappa$, the successor cardinal $\kappa^+$, the least cardinal greater than $\kappa$, is regular. The proof uses the axiom of choice, to choose for each ordinal below $\kappa^+$ a surjection onto it from $\kappa$. Mathlib states: for every cardinal $c$ with $\aleph_0 \le c$, the successor $\operatorname{succ} c$, the least cardinal greater than $c$, is regular.

## Sources

- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §14, Theorem 116 (every successor cardinal ℵ_{α+1} is regular), whose proof uses the axiom of choice. <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the regularity of successor cardinals: `Cardinal.isRegular_succ`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Regular.lean#L76.
