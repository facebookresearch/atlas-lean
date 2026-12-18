# Elaboration judgments for generative ML modules

In a target context $\Gamma$, write $\leadsto$ for elaboration. A signature $S$ or declaration $D$ produces an abstract semantic signature $\Xi$. A module $M$ or binding $B$ produces both $\Xi$ and a target term $e$, written $\Gamma\vdash M:\Xi\leadsto e$ and similarly for $B$. A path uses a separate judgment with a concrete signature $\Sigma$. These are mutually defined relations, not tests that the output already has the indicated target type.

The core supplies kind elaboration $K\leadsto\kappa$, type elaboration $T:\kappa\leadsto U$, expression elaboration $E:A\leadsto e$ and coercions $A\le A'\leadsto f$ between core types represented in the target. All use the current $\Gamma$, suppressed below. Bars denote lists, possibly empty. Substitutions are simultaneous, with one witness per variable. Packing and unpacking iterate over the list: for no witnesses packing returns the payload and unpacking is a term `let`.

**Signatures and declarations.** A structure signature uses the result of its declarations. An empty declaration yields the empty record type. Each named declaration contributes a field labelled $\ell_X$:

- A value specification uses $[A]$ for the elaborated type $A$ of kind $\Omega$. A manifest type uses $[=U:\kappa]$ for the elaborated operator and its kind. An abstract type of elaborated kind $\kappa$ gives $\exists\alpha:\kappa.\{\ell_X:[=\alpha:\kappa]\}$ with fresh $\alpha$.
- A signature definition with result $\Xi$ uses $[=\Xi]$. A module specification with result $\exists\bar\alpha.\Sigma$ gives $\exists\bar\alpha.\{\ell_X:\Sigma\}$. Inclusion takes over a structure signature with its binders.
- In $D_1;D_2$, open the first result by extending the context with its type variables and its fields as identifier bindings. Elaborate the second there. Require disjoint field labels, concatenate the binder lists in order and combine the fields.

For $(X:S_1)\to S_2$, elaborate $S_1$ to $\exists\bar\alpha.\Sigma$ and $S_2$ under $\Gamma,\bar\alpha,X:\Sigma$ to $\Xi$. Return $\forall\bar\alpha.\Sigma\to\Xi$. A `where type` refinement requires the designated field to be $[=\alpha:\kappa]$ for an outer existential variable. Elaborate the refining type at $\kappa$ in the original context, remove that binder and substitute the result for $\alpha$ throughout the concrete signature.

**Matching and subtyping.** A match $\Sigma\le\exists\bar\alpha.\Sigma'\uparrow\bar U\leadsto f$ requires witnesses $\bar U$ of the respective kinds in $\Gamma$ and a subtyping derivation $\Sigma\le\Sigma'[\bar U/\bar\alpha]\leadsto f$. Subtyping produces a coercion:

- For values, coerce the payload by core subtyping and rewrap it. Type fields require equivalent operators of the same kind and use identity. Signature fields require subtyping in both directions and return the target's signature term.
- For structures, project the fields required by the target and coerce each to the corresponding target field.
- To coerce $\forall\bar\alpha.\Sigma\to\Xi$ to $\forall\bar\beta.\Sigma'\to\Xi'$, work under $\bar\beta$. Match $\Sigma'$ against $\exists\bar\alpha.\Sigma$, obtaining $\bar U,f_1$, and coerce $\Xi[\bar U/\bar\alpha]$ to $\Xi'$ by $f_2$. Send a functor $g$ to $\Lambda\bar\beta.\lambda x:\Sigma'.\,f_2(g\,\bar U\,(f_1\,x))$.
- Between abstract signatures, open the source, match its concrete part against the target under the opened binders, then repack the coerced payload with the match witnesses.

**Modules and bindings.** An identifier with concrete signature in $\Gamma$ translates to itself with that signature. A structure uses its bindings' result. Projection opens the package, selects the named field and repacks it with all the same type witnesses.

- For a functor, elaborate the parameter signature to $\exists\bar\alpha.\Sigma$ and the body under $\Gamma,\bar\alpha,X:\Sigma$ to $\Xi,e$. Return $\forall\bar\alpha.\Sigma\to\Xi$ and $\Lambda\bar\alpha.\lambda X:\Sigma.\,e$.
- For $X_1\,X_2$ with $\Gamma(X_1)=\forall\bar\alpha.\Sigma\to\Xi$, match $\Gamma(X_2)$ against $\exists\bar\alpha.\Sigma$. With witnesses $\bar U$ and coercion $f$, return $\Xi[\bar U/\bar\alpha]$ and $X_1\,\bar U\,(f\,X_2)$.
- For sealing $X\mathbin{:>}S$, match $\Gamma(X)$ against the elaboration $\Xi$ of $S$. Return $\Xi$ itself and pack $f\,X$ with the match witnesses $\bar U$ at $\Xi$, hiding them rather than substituting them in the output signature.
- An empty binding gives the empty record and its type. Value, type and signature bindings make singleton records labelled $\ell_X$ with the corresponding atomic term and signature. A module binding opens the module result, requires a non-atomic concrete signature, and repacks a singleton record containing the payload. Inclusion passes through a structure result.
- For $B_1;B_2$, open the first result as for declarations. Bind its identifiers to the corresponding projections when computing the second term. Open the second result and repack with both lists of type variables in order. The record keeps all second fields and precisely the first fields whose labels the second does not supply.

**Paths.** If the module judgment for $P$ gives $\exists\bar\alpha.\Sigma,e$, require $\Gamma\vdash\Sigma:\Omega$ before adding any of $\bar\alpha$. The path judgment gives $\Sigma$ and the unpacked payload. For a path term $p$ with signature $[A]$, expression elaboration yields $p.\mathsf{val}$ at $A$. For $[=U:\kappa]$ or $[=\Xi]$, type or signature elaboration yields $U$ at $\kappa$ or $\Xi$, respectively.

## Depends on

- [Syntax of ML modules with generative functors](generative-ml-module-syntax.md)
- [Target typing for ML module elaboration](ml-module-target-typing.md)
- [Semantic signatures for generative ML modules](generative-ml-semantic-signatures.md)

## Proof depends on

None.

## Expansion

Separate the core interface and path rules, signature and declaration elaboration, matching with coercion synthesis, and module and binding elaboration. Keep the recursive premises in one simultaneous rule system.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView: §3, pp. 11–12, Fig. 7 (substitution and iterated packages); §4, Figs. 8–11 (judgments, signatures and declarations), Fig. 13 and pp. 18–20 (matching and coercions), Fig. 14 and pp. 21–22 (modules and bindings), Fig. 17, p. 25 (paths).
