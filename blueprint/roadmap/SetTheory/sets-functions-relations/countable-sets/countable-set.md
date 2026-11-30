# Countable set

A set $A$ is *countable* if some function from $A$ to the set $\mathbb{N} = \{0, 1, 2, \dots\}$ of natural numbers is injective. Equivalently, $A$ is finite or countably infinite, that is, equinumerous with $\mathbb{N}$; in particular the empty set and every finite set are countable. A set that is not countable is *uncountable*. Mathlib states the definition for a set $s$ of elements of a type $\alpha$: $s$ is countable when the type of elements of $s$ is countable, and a type is countable when there exists an injective function from it to $\mathbb{N}$. Applied to the type of elements of a set $A$, this is the definition above.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §9, Definition 9.7 (countable: finite or countably infinite) and Corollary 9.9 (a set is countable if and only if it injects into ω). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §5.2, Definition 5.2 (countable: empty or enumerated). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for countable sets as sets whose type of elements is countable: `Set.Countable`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Countable.lean#L40-L47.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for countable types as types with an injection into the natural numbers: `Countable`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/Countable/Defs.lean#L38-L42.
