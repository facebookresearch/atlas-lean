# The induction axiom of Presburger arithmetic

Let $k \in \mathbb{N}$ and let $\varphi(x, y_1, \dots, y_k)$ be a formula of the language of Presburger arithmetic ($0$, $S$, $+$, $<$, $=$) with one bound variable $x$ (the induction variable) and free variables among the parameters $y_1, \dots, y_k$. The induction axiom for $\varphi$ is the sentence

$$
\forall y_1 \cdots \forall y_k\; [\varphi(0, \vec y) \to (\forall x\, (\varphi(x, \vec y) \to \varphi(S x, \vec y)) \to \forall x\, \varphi(x, \vec y))],
$$

obtained by universally closing over the parameters. This is the induction schema with parameters.

## Remarks

Unlike the [arithmetic language with multiplication](../../peano-arithmetic-and-robinson-s-q/arithmetic-language.md), this [language](presburger-language.md) has a primitive binary order relation and no multiplication symbol. The same induction pattern applies to each language’s own formulas; neither displayed symbol list is literally contained in the other.

## Sources

- [`Cslib.Logic.PresburgerWanted.Presburger.inductionAxiom`](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/WantedExt/TheoryOfComputation/PresburgerDecidabilityWanted.lean#L127-L132), the formal definition; [the signature](https://github.com/facebookresearch/atlas-lean/blob/015cad75057dd7a6c49faa00ea11d9cfa10e6a0d/WantedExt/TheoryOfComputation/PresburgerDecidabilityWanted.lean#L26-L44) specifies which formulas can be substituted.
- H. B. Enderton, *A Mathematical Introduction to Logic*, 2nd ed. (2001), §3.7, pp. 269–270. Enderton gives universal closures of induction formulas for Peano arithmetic, with the base and step conjoined in the antecedent. The displayed sentence uses the equivalent curried form in the ordered additive language.
