# Domain-free βΔ-reduction and conversion

Use the type-free syntax of [The λΔ-calculus](the-lambda-delta-calculus.md), without type annotations on either binder. Restrict the domain-free rules of Barthe, Hatcliff and Sørensen to this syntax. They require no typing judgment.

For terms $M,N$ and variables $x,y,z$, write $M[x:=N]$ for capture-avoiding substitution. Work up to renaming of bound variables, taking binder names distinct from each other and from free variables. A step $\to_{\beta\Delta}$ contracts one of the following redexes at any position, including under either binder and on either side of an application:

- $(\lambda x.\,M)\,N \to_{\beta\Delta} M[x:=N]$;
- $(\Delta x.\,M)\,N \to_{\beta\Delta} \Delta y.\,M[x:=\lambda z.\,y\,(z\,N)]$, with $y,z$ distinct and fresh;
- $\Delta x.\,x\,M \to_{\beta\Delta} M$ if $x$ is not free in $M$;
- $\Delta x.\,x\,(\Delta y.\,M) \to_{\beta\Delta} \Delta y.\,M[x:=y]$, whether or not $x$ occurs free in $M$.

Here $\Delta$ in the subscript denotes all three control rules together, written $\Delta^+$ in the source. With their type annotations erased, the three Church-style Δ rules of [The λΔ-calculus](the-lambda-delta-calculus.md) become the three Δ rules above, up to renaming of bound variables. Conversion $=_{\beta\Delta}$ is the reflexive, symmetric and transitive closure of this step relation.

## Depends on

- [The λΔ-calculus](the-lambda-delta-calculus.md)
- [β-reduction](../../untyped-lambda-calculus/beta-reduction-and-confluence/beta-reduction.md)
- [Abstract reduction system](../../../../Logic/first-order-logic/term-rewriting/abstract-reduction-system.md)

## Sources

- G. Barthe, J. Hatcliff and M. H. Sørensen, [*A Notion of Classical Pure Type System (Preliminary version)*](https://ir.cwi.nl/pub/1939/1939D.pdf), *Electronic Notes in Theoretical Computer Science* 6 (1997), Definitions 2.1 and 2.5 to 2.7 (closures, variables and substitution), Definition 3.10 (domain-free β and Δ) and §8.3.2, Definition 8.4 (the two additional rules).
