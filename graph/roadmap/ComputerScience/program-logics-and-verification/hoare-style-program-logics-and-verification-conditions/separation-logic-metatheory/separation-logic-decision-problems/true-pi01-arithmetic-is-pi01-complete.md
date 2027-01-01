# Truth of Π⁰₁ arithmetic sentences is Π⁰₁-complete

Use the first-order language of arithmetic with equality, zero $0$, successor $s$, addition $+$, multiplication $\times$, and order $\le$. Interpret all symbols in the usual way on $\mathbb N=\{0,1,\ldots\}$, in particular $s(n)=n+1$. A bounded quantifier $\forall x\le t\,C$ abbreviates $\forall x(x\le t\to C)$, and $\exists x\le t\,C$ abbreviates $\exists x(x\le t\land C)$, with $x$ not occurring in the bound term $t$. A bounded formula uses only bounded quantifiers. A sentence is a formula with no free variables.

Fix an effective syntax coding with decidable recognition of sentences of the form $\forall x\,B$, where $B$ is bounded. The set of codes of such sentences true in the standard model is $\Pi^0_1$-complete under computable many-one reductions. A number not coding a sentence of the indicated form is not in the set. Here truth is not provability in Peano arithmetic.

## Proof sketch

Given a well-formed sentence of the indicated shape and a natural number $n$, evaluate its bounded matrix at $x=n$ by evaluating terms and searching each finite quantifier range. Truth of the sentence is a universal quantification over $n$ of this decidable test.

For hardness, use the arithmetization of halting in the proof of Corollary 5.5. From a machine index $e$, effectively form a sentence $\exists z\,D_e(z)$ with bounded matrix, true exactly when machine $e$ halts on input $e$; $z$ supplies a computation witness. Negation gives the required sentence $\forall z\,\neg D_e(z)$. For any $\Pi^0_1$ set, one can effectively compile each input into a machine that ignores its own input and searches for a counterexample to the universal decidable predicate defining the set. Its diagonal nonhalting is therefore equivalent to membership in the set. Composing with the arithmetic sentence construction proves hardness.

## Depends on

- [The arithmetical class Πₙ](../../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on

- Effective arithmetization of diagonal halting by an existential sentence with a bounded matrix, as used in the proof of Corollary 5.5.

## Sources

- Sohei Ito and Makoto Tatsuta, *Encoding Peano Arithmetic in a Minimal Fragment of Separation Logic*, Logical Methods in Computer Science 22(2), Article 22, 2026, <https://doi.org/10.46298/lmcs-22(2:22)2026>. Section 2 defines the arithmetic language and bounded formulas; the proof of Corollary 5.5 gives the halting arithmetization used for hardness, and Proposition 7.1 uses the resulting arithmetic source problem.
