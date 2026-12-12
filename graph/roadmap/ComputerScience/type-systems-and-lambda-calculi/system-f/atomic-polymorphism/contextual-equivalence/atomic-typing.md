# Typing in atomic System F

Atomic System F, $\mathrm F_{\mathrm{at}}$, has types $A,B ::= X \mid A\to B \mid \forall X.\,A$, where $X$ ranges over type variables. It has the typing rules of System F, with one restriction: the witness in universal elimination must be a type variable. Thus from $\Gamma\vdash t:\forall X.\,A$ one may infer a term of type $A[Y/X]$ for any type variable $Y$, with capture-avoiding substitution. An arrow or a quantified type cannot serve as this witness.

In the Church-style calculus the term in the conclusion is the explicit type application $t[Y]$. In the Curry-style calculus it is the same unannotated lambda term $t$ as in the premise. In both presentations universal introduction retains the side condition that the generalized type variable is not free in the types assigned by $\Gamma$.

## Depends on

- [Scoped types of pure System F](../../scoped-pure-system-f/ty.md)
- [Extrinsic typing of pure System F terms](../../the-five-typing-rules-of-pure-system-f/typing.md)
- [Curry-style System F](../../curry-style-system-f/curry-style-system-f.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §2, pp. 27:4–5, especially Figure 2 and the restriction on witnesses.
