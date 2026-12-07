# Strong normalization of System T

Every [term](../system-t-syntax-and-substitution/tm.md) of System T, of any type and in any context, is strongly normalizing under [full reduction](../system-t-full-reduction/step.md): there is no infinite sequence of reduction steps starting from it.

## Remarks

System T here is the calculus of Girard, Lafont and Taylor (Section 7.1) restricted to the type $\mathrm{nat}$ of natural numbers, their $\mathrm{Int}$, and function types: it has neither their Booleans, with $\mathrm{T}$, $\mathrm{F}$ and $\mathrm{D}$, nor the products of Section 3.1.1. Its recursor is a term former: $\mathrm{R}\,u\,v\,t$ has type $A$ when $u$ has type $A$, $v$ has type $A \to \mathrm{nat} \to A$ and $t$ has type $\mathrm{nat}$, and $\mathrm{R}\,u\,v\,(\mathrm{S}\,t)$ reduces to $v\,(\mathrm{R}\,u\,v\,t)\,t$ (Sections 7.1.2 and 7.1.4). [Gödel's System T](../part-01/godel-s-system-t.md) presents the calculus with constants $0$, $\mathrm{S}$ and $\mathrm{R}_A$ and a step function of type $\mathrm{nat} \to A \to A$.

Girard, Lafont and Taylor (Chapters 6 and 7, Section 7.2) prove strong normalization for every term of their calculus, Booleans and pairs included, by Tait's reducibility method. Consequently, since closed normal terms of type $\mathrm{nat}$ are numerals, every closed term of type $\mathrm{nat} \to \mathrm{nat}$ defines a total computable function on the natural numbers.

## Informally uses

- [Reducibility for System T](../part-01/reducibility-for-system-t.md): the method of the source's proof.

## Sources

- J.-Y. Girard, Y. Lafont and P. Taylor, *Proofs and Types*, Cambridge University Press, 1989, Section 3.1.1 and Chapters 6 and 7
