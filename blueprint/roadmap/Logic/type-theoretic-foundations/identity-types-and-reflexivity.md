# Identity types and reflexivity

In intensional type theory, given a type $A:\mathcal U$ and terms $a,b:A$, the identity type $a=_A b$ lies in $\mathcal U$. Its introduction rule gives $\mathsf{refl}_a:a=_A a$ for every $a:A$. A term $p:a=_A b$ is a witness of propositional equality; the judgment that two expressions are definitionally equal is not itself such a type.

For example, reflexivity can be given the type $(\lambda x.x)(a)=_A a$ by computation and conversion. The existence of a variable $p:a=_A b$ in a context does not, in this intensional theory, introduce a rule that makes $a$ and $b$ judgmentally equal.

## Depends on

- [Dependent functions and application](dependent-functions-and-application.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §§1.1, 1.4 and 1.12 (judgments, computation, identity formation and introduction).
