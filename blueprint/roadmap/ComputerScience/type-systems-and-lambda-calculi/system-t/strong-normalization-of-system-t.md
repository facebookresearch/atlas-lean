# Strong normalization of System T

Every [term](system-t-syntax-and-substitution/tm.md) of [Gödel's System T](godel-s-system-t.md), of any type and in any context, is strongly normalizing under [full reduction](system-t-full-reduction/step.md): there is no infinite sequence of reduction steps starting from it.

## Remarks

Girard, Lafont and Taylor (Chapters 6 and 7, Section 7.2) prove it for well-typed terms by Tait's reducibility method. Consequently, since closed normal terms of type $\mathrm{nat}$ are numerals, every closed term of type $\mathrm{nat} \to \mathrm{nat}$ defines a total computable function on the natural numbers.

## Informally uses

- [Reducibility for System T](reducibility-for-system-t.md): the method of the source's proof.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989, Chapters 6 and 7
