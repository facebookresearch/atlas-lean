# Hartogs' lemma: for every set, some ordinal does not inject into it

For every set $X$ there is an ordinal $\alpha$ such that no function from $\alpha$ to $X$ is injective, that is, $|\alpha| \not\le |X|$. The lemma is a theorem of Zermelo–Fraenkel set theory without the axiom of choice: its proof uses the power set, separation and replacement axioms and no form of choice. One such ordinal is the set of the order types of all well-orderings of subsets of $X$. It is the least such ordinal, the *Hartogs number* of $X$, because every smaller ordinal is the order type of a well-ordering of a subset of $X$ and so injects into $X$.

## Depends on

- [Ordinal: the order type of a well-order](../../ordinals/ordinal.md)

## Proof depends on

- [Well-order](../../ordinals/well-order.md)
- [The ordinals are well-ordered](../../ordinals/ordinals-well-ordered.md)

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §12, Theorem 12.13 (Hartogs's Theorem), whose proof uses Replacement. <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §16.3, Lemma 16.3 (in ZF; the ordinal of order types of well-orderings of subsets). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- Friedrich Hartogs, Über das Problem der Wohlordnung, *Mathematische Annalen* 76 (1915), 438–443.
