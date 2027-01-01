# Translation of imperative state to polymorphic linear lambda-calculus

Imperative Algol-like languages with stack-allocated local variables translate into a *polymorphic linear $\lambda$-calculus* by representing commands as linearly threaded state transformers $S \multimap S$ of the ambient store type $S$. This describes the state-passing types; soundness and preservation of representation independence require a specified source fragment, term translation and parametricity proof.

Under the state-passing linear translation, a store of the ambient type $S$ is passed as a linear resource that cannot be duplicated or discarded. The translation is indexed by $S$, and each storage variable in scope is translated into a pair of reusable operations on $S$, a reader $S \multimap (!\tau \otimes S)$ and a writer $!\tau \multimap (S \multimap S)$:

- commands denote linear endomorphisms $\llbracket \mathbf{comm} \rrbracket_S = S \multimap S$, which may use the operations of the variables in scope (so the abstract store token is threaded through and cannot be duplicated; the values read from a cell are unrestricted, so a command can still save the value of a cell and restore it later);
- expressions denote maps $\llbracket \mathbf{exp}[\tau] \rrbracket_S = S \multimap (!\tau \otimes S)$, which give a value and return a store. In a fragment whose expressions only read, the translated expressions are state-preserving readers: the store comes back unchanged. The type does not force this, and it fails for the expressions with side effects that the theorem below allows;
- a local variable block $\mathbf{new}\, x\, \mathbf{in}\, C$ moves from the store type $S$ to the extended store type $S \otimes {!}\mathrm{Val}$, initializes the new cell, runs $C$ with the operations of the outer variables lifted to the larger store and with those of the new cell, and discards the cell upon block exit, which linearity allows because its content has the discardable type $!\mathrm{Val}$.

The store type is an index, not a quantified variable: by parametricity a terminating command of type $\forall \alpha.\, \alpha \multimap \alpha$ is the identity, so that type would exclude assignment. Polymorphism enters only for extensions of the store: a procedure that is polymorphic in an opaque extension $\alpha$ can pass $\alpha$ on, but cannot update it if given no operations or callbacks accessing it.

**Target: soundness and preservation of local-state equivalences.** Linearity forbids duplicating the store, and polymorphism hides a local extension of the store from non-local procedures. The translation should therefore be sound for the operational semantics of the source language and preserve the equivalences of local state that parametricity gives, representation independence and non-interference. The types above do not prove this. A proof has to fix three things: the source fragment with its operational semantics, the translation of its terms, and a parametricity theorem for the target calculus.

**Theorem (O'Hearn and Reynolds, cited, not proved here).** Let the source language be Idealized Algol, that is PCF with assignment and block-local variables, where expressions may change the store. It has a translation of this kind into a linear $\lambda$-calculus with predicative polymorphism, and the target calculus has a model by strict continuous functions with binary relational parametricity, such that a closed command converges if and only if its translation does not denote $\bot$. Consequently two terms whose translations have the same denotation in this model are contextually equivalent. For closed terms of a type $(\varphi_1\times\dots\times\varphi_n\to\varphi)\to\varphi_0$ with all $\varphi$'s primitive the converse holds as well.

## Depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Parametricity for local variables](parametricity-for-local-variables.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Proof depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Parametricity for local variables](parametricity-for-local-variables.md)
- [Affine typing](../../linear-lambda-calculus-typing/affine-typing.md)

## Sources

- P. W. O'Hearn and J. C. Reynolds, "From Algol to Polymorphic Linear Lambda-Calculus", *Journal of the ACM* 47(1), 2000, pp. 167–223, [DOI 10.1145/331605.331611](https://doi.org/10.1145/331605.331611), in the numbering of the authors' preprint: Sections 2.1 (Idealized Algol), 3 (target calculus), 4.1 and 5.1 (translations of types and terms), 6 (the model), Section 8.1 with Proposition 8 and the paragraph after it on Lent's adequacy theorem for the functor-category model, and Section 10.3 with Theorem 25.
- J.-Y. Girard, "Linear Logic", *Theoretical Computer Science* 50(1), 1987, pp. 1–101, [DOI 10.1016/0304-3975(87)90045-4](https://doi.org/10.1016/0304-3975(87)90045-4), Sections 1–5.
- M. Hasegawa, "Linearly Used Effects: Monadic and CPS Transformations into the Linear Lambda Calculus", *Proceedings of FLOPS 2002*, LNCS 2441, Springer, 2002, pp. 167–182, [DOI 10.1007/3-540-45788-7_10](https://doi.org/10.1007/3-540-45788-7_10), Sections 2–4.
