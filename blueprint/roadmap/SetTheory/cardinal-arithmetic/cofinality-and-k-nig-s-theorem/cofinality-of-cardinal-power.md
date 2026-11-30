# The cofinality of κ^λ is greater than λ

Let $\kappa$ and $\lambda$ be cardinals with $\kappa \ge 2$ and $\lambda$ infinite. Then $\operatorname{cf}(\kappa^\lambda) > \lambda$. In particular $\operatorname{cf}(2^{\aleph_0}) > \aleph_0$, so $2^{\aleph_0} \neq \aleph_\omega$, since $\operatorname{cf}(\aleph_\omega) = \aleph_0$. The proof derives it from König's theorem and uses the axiom of choice. Mathlib states: for cardinals $a$ and $b$ with $\aleph_0 \le a$ and $1 < b$, $a < \operatorname{cof}(\operatorname{ord}(b^a))$, where $\operatorname{ord}(b^a)$ is the least ordinal of cardinality $b^a$ and $\operatorname{cof}$ is the cofinality, a cardinal.

## Sources

- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §14, Theorem 120 (cf(κ^λ) > λ for κ ≥ 2 and infinite λ, so 2^ℵ₀ ≠ ℵ_ω), proved from König's theorem. <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §16, Theorem 16.15 (the cofinality of 2^κ is greater than κ). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the cofinality bound for cardinal powers: `Cardinal.lt_cof_ord_power`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Cofinality/Ordinal.lean#L420.
