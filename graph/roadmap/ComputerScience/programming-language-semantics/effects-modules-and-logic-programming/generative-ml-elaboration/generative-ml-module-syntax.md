# Syntax of ML modules with generative functors

Let $E$, $T$ and $K$ range over expressions, types and kinds of a chosen core language. Identifiers $X$ share one namespace. The module language extends both types and expressions with paths $P$. A path can be any module syntactically. The following categories are defined together:

- A module $M$ is an identifier, a structure $\{B\}$, a projection $M.X$, a functor $\mathsf{fun}\ X:S\Rightarrow M$, an application $X_1\,X_2$ or a sealing $X\mathbin{:>}S$. Only identifiers occur as the two operands of primitive application and as the module operand of primitive sealing.
- A binding $B$ is empty, a sequence $B_1;B_2$, an inclusion $\mathsf{include}\ M$, or a binding of a name to an expression, type, module or signature, respectively `val X = E`, `type X = T`, `module X = M` or `signature X = S`.
- A signature $S$ is a path, a structure specification $\{D\}$, a functor specification $(X:S_1)\to S_2$ or a refinement `S where type q = T`, where $q$ starts with an identifier and continues with zero or more projections.
- A declaration $D$ is empty, a sequence $D_1;D_2$, an inclusion $\mathsf{include}\ S$, or one of `val X : T`, `type X : K`, `type X = T`, `module X : S` and `signature X = S`. The two type forms specify an abstract component of given kind and a manifest component of given type, respectively.

This is the second-class module language. Functors may take or return functors. They are generative: abstract types introduced by the body are fresh on each application, even with the same argument.

## Depends on

None.

## Proof depends on

None.

## Expansion

Separate the interface for core syntax with paths from the mutually recursive categories for modules, bindings, signatures and declarations. Keep the identifier restrictions on the primitive forms distinct from the derived forms with general operands.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView: §2, pp. 5–7, Figs. 1–2 (grammar and derived forms); §1, p. 4 and §7, opening paragraph, p. 37 (scope and generativity).
