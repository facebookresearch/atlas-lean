# Simple typing for the GTLC's static fragment

Use the same constants and their declared types as in the gradually typed λ-calculus. Simple types are built from $\mathrm{int}$ and $\mathrm{bool}$ by the arrow constructor, without the unknown type. Let $\Gamma$ assign simple types to variables. For a fully annotated term $e$, ignore the source-position labels on its applications. The simple typing judgment $\Gamma\vdash_S e:T$ is the least relation given by these four rules:

- A constant has its declared type in every context.
- A variable $x$ has type $\Gamma(x)$ when $x$ is bound in the context.
- The abstraction $\lambda x:A.\,b$ has type $A\to B$ if $b$ has type $B$ in the context extended with $x:A$, shadowing any earlier binding for $x$.
- The application $f\,a$ has type $B$ if, in the same context, $f$ has type $A\to B$ and $a$ has type $A$.

## Depends on

- [Fully annotated GTLC terms](fully-annotated-terms.md)
- [Static gradual types](../../../syntax-and-consistency-of-gradual-types/is-static.md)
- [Constants of gradual types](../../../syntax-and-consistency-of-gradual-types/const.md)

## Proof depends on

None (definition).

## Sources

- J. G. Siek, M. M. Vitousek, M. Cimini and J. T. Boyland, [“Refined Criteria for Gradual Typing”](https://doi.org/10.4230/LIPIcs.SNAPL.2015.274), SNAPL 2015, §3 (pp. 279–280, Figure 3 and comparison with the STLC application rule) and §4.1 (p. 282, the judgment $\vdash_S$).
- J. G. Siek and W. Taha, [“Gradual Typing for Functional Languages”](https://www.schemeworkshop.org/2006/13-siek.pdf), Scheme and Functional Programming 2006, §2, Figure 2 and “Relation to the simply-typed λ-calculus” (p. 83).
