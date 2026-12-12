# The GTLC rejects an integer increment applied to true

Suppose the constant $\mathrm{inc}$ has type $\mathrm{int}\to\mathrm{int}$ and $\mathrm{true}$ has type $\mathrm{bool}$. For any application label $\ell$, there is no gradual type $T$ such that the closed application $(\mathrm{inc}\;\mathrm{true})^\ell$ has type $T$ in the empty GTLC context.

## Depends on

- [The gradually typed λ-calculus](../the-gradually-typed-lambda-calculus.md)
- [Constants of gradual types](../../../syntax-and-consistency-of-gradual-types/const.md)

## Proof depends on

- [Matching an arrow](../../../syntax-and-consistency-of-gradual-types/fun-match-arr.md)
- [Type consistency](../../../syntax-and-consistency-of-gradual-types/consistent.md)

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [“Refined Criteria for Gradual Typing”](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274), SNAPL 2015, §3 (pp. 279–280, application, consistency and function matching) and §4.1 (p. 282, the example between Theorems 1 and 2).
