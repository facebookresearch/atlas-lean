# Relative separable closure

For an extension $E/F$, its relative separable closure is the intermediate field in $E$ consisting of those $x$ for which the minimal polynomial over $F$ is coprime to its formal derivative. The minimal polynomial of a nonintegral element is taken to be zero. The field has the induced addition, multiplication, negation, inversion, zero and one of $E$ and contains the image of $F$.

## Idea

In characteristic $p>0$, consider an element outside the base with minimal polynomial $X^p-a$. The derivative is zero, so the polynomial is not coprime to its derivative. Such an element is algebraic but is [excluded from the relative separable closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/PerfectClosure.lean#L125 "separableClosure_inf_perfectClosure").

## Statements

- [The intermediate field of separable elements](the-intermediate-field-of-separable-elements.md) — `separableClosure`.
