# Two natural numbers whose initial segments are equinumerous are equal

For natural numbers $m$ and $n$, the sets $\{0, 1, \dots, m - 1\}$ and $\{0, 1, \dots, n - 1\}$ are equinumerous if and only if $m = n$. So a finite set is equinumerous with $\{0, \dots, n - 1\}$ for exactly one $n$, its number of elements. With the von Neumann natural numbers, where $n = \{0, 1, \dots, n - 1\}$, this says that distinct natural numbers are not equinumerous. Mathlib states that there is a bijection between $\operatorname{Fin} m$ and $\operatorname{Fin} n$ if and only if $m = n$, where $\operatorname{Fin} n$ is the type of natural numbers less than $n$.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §9, Theorem 9.3 (distinct natural numbers are not equinumerous). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §14.4, Proposition 14.5 (for n, m ∈ ω, n = m if and only if n ≈ m). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the bijections between initial segments of the natural numbers: `Fin.equiv_iff_eq`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Fin/Embedding.lean#L98.
