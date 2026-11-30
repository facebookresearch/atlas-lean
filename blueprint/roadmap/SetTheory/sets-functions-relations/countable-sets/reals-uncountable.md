# The real numbers are uncountable

The set $\mathbb{R}$ of real numbers is uncountable: no function from $\mathbb{R}$ to the set $\mathbb{N}$ of natural numbers is injective, so no sequence lists every real number. This is Cantor's theorem on the non-denumerability of the continuum; it follows from $|\mathbb{R}| = 2^{\aleph_0}$ and $\aleph_0 < 2^{\aleph_0}$. Mathlib states that the set of all real numbers, as a subset of the type $\mathbb{R}$, is not countable.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §10, Theorem 10.13 (|ℝ| = 2^ℵ₀) and Corollary 10.10 (ℵ₀ < 2^ℵ₀). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §5.5, Theorem 5.10 (℘(ℕ) is not countable), and §15.1, Theorem 15.6 (|ℝ| = 2^ω). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the uncountability of the set of real numbers: `Cardinal.not_countable_real`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Real/Cardinality.lean#L205-L206.
