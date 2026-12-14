# Barendregt's genericity lemma

An unsolvable argument is invisible to a term that produces a normal form: if applying $F$ to an unsolvable term yields a normal form, the same normal form is produced for every argument.

**Theorem (Barendregt, 1984).** Let $M$ be an unsolvable closed term of the untyped lambda calculus, that is, a term for which there is no sequence of closed arguments $N_1, \dots, N_k$ with $M N_1 \cdots N_k =_\beta \mathbf{I}$. Let $F$ be any lambda term and suppose $F M =_\beta N$ where $N$ is in $\beta$-normal form. Then $F P =_\beta N$ for every lambda term $P$. In particular, if $F M$ has a normal form then $F$ is constant on all arguments up to $\beta$-conversion, and the convertibility $F M =_\beta N$ cannot depend on the identity of $M$.

## Expansion

A formalization follows Barendregt's labelled-reduction proof. Label every subterm occurrence of the argument position with a fresh label, show that in a reduction of $F M$ to the normal form $N$ no labelled subterm can contribute a head symbol to $N$ (otherwise $M$ would be head normalizing and hence solvable), and conclude that the same reduction, with the labelled occurrences replaced by $P$, reaches $N$. The key technical ingredient is that an unsolvable term has no head normal form, so every reduction leaves its head redex available and the surrounding context must erase it.

An alternative route replaces labelled reduction by a Böhm-tree argument: the Böhm tree of an unsolvable term is the empty tree, and the normal form $N$ is a finite tree not containing the bottom symbol, so the continuity of the Böhm tree operation forces $N$ to be reached from a finite approximant of $F$ that ignores its argument.

Key unstated prerequisites needed before this node is ready for formalization:

- Labelled lambda terms and the labelled reduction relation, with the preservation of labels under substitution.
- The statement that unsolvable terms have no head normal form, in the exact form used to block head contributions.
- A continuity or finiteness lemma stating that a $\beta$-normal form is reached through finitely many contractions, each depending on finitely many argument occurrences.

## Depends on

- [Solvable terms are those with a head normal form](../solvability-and-bohm-s-theorem/solvable-terms-are-those-with-a-head-normal-form.md)
- [Head normal forms and solvable terms](../solvability-and-bohm-s-theorem/head-normal-forms-and-solvable-terms.md)

## Proof depends on

- [Solvable terms are those with a head normal form](../solvability-and-bohm-s-theorem/solvable-terms-are-those-with-a-head-normal-form.md)
- [Head normal forms and solvable terms](../solvability-and-bohm-s-theorem/head-normal-forms-and-solvable-terms.md)
- [Church–Rosser theorem for β-reduction](../beta-reduction-and-confluence/church-rosser-theorem-for-beta-reduction.md)

## Sources

- H. P. Barendregt, *The Lambda Calculus: Its Syntax and Semantics*, revised edition, Studies in Logic and the Foundations of Mathematics 103, North-Holland, 1984, chapter 14 (Labelled Reduction), [https://doi.org/10.1016/B978-0-444-87508-2.50023-X](https://doi.org/10.1016/B978-0-444-87508-2.50023-X) (Proposition 14.3.24 — genericity lemma).
