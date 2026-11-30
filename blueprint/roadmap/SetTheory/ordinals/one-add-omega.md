# One plus omega is omega, so ordinal addition is not commutative

$1 + \omega = \omega$, where $\omega$ is the order type of the natural numbers: putting one new element before a copy of the natural numbers gives a copy of the natural numbers. Since $\omega < \omega + 1$, this gives $1 + \omega \neq \omega + 1$, so ordinal addition is not commutative. Mathlib states the equation $1 + \omega = \omega$, with $\omega$ the order type of the natural numbers in their usual order.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §14, Examples (c) and (d) after Definition 14.1, and Conclusion 14.2. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §13.3, Proposition 13.8 (1 + ω = ω < ω + 1). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the equation 1 + ω = ω: `Ordinal.one_add_omega0`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Arithmetic.lean#L940-L941.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for ω as the order type of the natural numbers: `Ordinal.omega0`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Basic.lean#L761-L763.
