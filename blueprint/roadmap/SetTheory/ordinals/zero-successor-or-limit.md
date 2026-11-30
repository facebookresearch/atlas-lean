# Every ordinal is zero, a successor or a limit

Every ordinal $\alpha$ is $0$, a successor ordinal $\beta + 1$ for some ordinal $\beta$, or a limit ordinal, one that is neither $0$ nor a successor ordinal. Mathlib states: every ordinal $o$ equals $0$, or equals $\operatorname{succ} b$ for some ordinal $b$, or is a successor limit. Here $\operatorname{succ} b$ is the least ordinal greater than $b$, which is $b + 1$, and $o$ is a successor limit when it is not minimal, that is $o \neq 0$, and covers no ordinal: there is no $b < o$ with no ordinal strictly between $b$ and $o$, which says that $o$ is not a successor ordinal. The three cases exclude each other.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §12, Definition 12.9 (successor and limit ordinals) and Theorem 12.10. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.10, Definition 10.29 (successor and limit ordinals). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the trichotomy of ordinals into zero, successors and limits: `Ordinal.zero_or_succ_or_isSuccLimit`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L145-L146.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for successor limits: `Order.IsSuccLimit`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Limit.lean#L73-L84.
