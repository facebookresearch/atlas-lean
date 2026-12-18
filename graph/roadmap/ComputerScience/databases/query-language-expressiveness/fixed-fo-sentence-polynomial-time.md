# Polynomial-time evaluation of a fixed first-order sentence

Fix a finite relational vocabulary and a first-order sentence $\Phi$ over it. Here first-order formulas are built from relation and equality atoms using Boolean connectives and quantifiers over individual elements of the universe, and a sentence has no free variables. There are constants $C>0$ and an integer $d\ge 0$, depending only on the vocabulary and $\Phi$, and a deterministic Turing machine that, given the relational bit-table encoding $e(\mathcal A)$ of any finite nonempty structure $\mathcal A$ over that vocabulary, decides whether $\mathcal A\models\Phi$ in at most $C|e(\mathcal A)|^d$ machine transitions.

## Depends on

- [Data, expression, and combined model-checking complexity](model-checking-complexity-measures.md)

## Proof depends on

None.

## Sources

- Leonid Libkin, Elements of Finite Model Theory, Springer (2004), author's copy dated 7 February 2012, proof of Proposition 6.6, pp. 92–93, and opening of Section 6.6, pp. 99–100.
