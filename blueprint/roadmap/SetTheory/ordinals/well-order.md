# Well-order

A *well-order* on a set $A$ is a strict linear order $<$ on $A$ such that every nonempty subset of $A$ has a least element. Mathlib states the definition for a relation $r$ on a type $\alpha$: $r$ is a well-order when it is trichotomous, meaning that $a = b$ whenever neither $r\,a\,b$ nor $r\,b\,a$ holds, so that, classically, any $a$ and $b$ satisfy $r\,a\,b$, $a = b$ or $r\,b\,a$; and when it is well-founded, which classically means that every nonempty subset of $\alpha$ has an $r$-minimal element. Irreflexivity and transitivity are not assumed: Mathlib derives that such a relation is a strict total order, so that every nonempty subset has a least element, which is the definition above.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §11, Definition 11.1 (well-ordering: a strict total order in which every nonempty subset has a least element). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §10.3, Definition 10.1 (connected, with a minimal member in every nonempty subset). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for well-orders as trichotomous well-founded relations: `IsWellOrder`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/RelClasses.lean#L270-L274.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the strict total order of a well-order: the `IsTrans` and `IsStrictTotalOrder` instances of `IsWellOrder`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/RelClasses.lean#L278-L288.
