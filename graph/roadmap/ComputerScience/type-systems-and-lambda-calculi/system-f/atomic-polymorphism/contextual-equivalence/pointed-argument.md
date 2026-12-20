# The argument type associated with pointed inhabitation

Extend atomic System F with a new type constant $\clubsuit$ and a new term constant $\star:\clubsuit$; denote the extension by $\mathrm F_{\mathrm{at}}^{\clubsuit}$. Given a type $A$ of this extension, choose a fresh type variable $Y$. The type used for the left summand in the Boolean test is

$$
 A^*=Y\to A[Y/\clubsuit].
$$

Here $A[Y/\clubsuit]$ replaces occurrences of the **type constant** by the variable $Y$, avoiding capture. The type $A^*$ is a type of the original calculus, not of a language requiring either new constant. The arrow from $Y$ is present even when $\clubsuit$ does not occur in $A$.

## Depends on

- [Typing in atomic System F](atomic-typing.md)

## Proof depends on

None (definition).

## Sources

- P. Pistone and L. Tranchini, [“What’s Decidable About (Atomic) Polymorphism?”](https://doi.org/10.4230/LIPIcs.FSCD.2021.27), FSCD 2021, §6, p. 27:13, the definition of the extension and of $A^*$ preceding Lemma 20.
