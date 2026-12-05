# Functor-category equivalence for idempotent completion

Let $\mathcal C,\mathcal D$ be categories and suppose every idempotent in $\mathcal D$
splits. Extension to the Karoubi envelope gives the equivalence

$$
[\mathcal C,\mathcal D]\simeq[\operatorname{Kar}(\mathcal C),\mathcal D].
$$

For $F:\mathcal C\to\mathcal D$, the extension sends a formal direct factor $(X,e)$
to a chosen splitting object of $F(e)$. Its inverse is naturally isomorphic to restriction
along the inclusion $j_{\mathcal C}:\mathcal C\to\operatorname{Kar}(\mathcal C)$.
The equivalence includes the natural isomorphisms identifying extension followed by
restriction, and restriction followed by extension, with their identity functors.
No idempotent-completeness hypothesis on $\mathcal C$ is required.

## Sources

- Mathlib, [`CategoryTheory.Idempotents.karoubiUniversal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/FunctorExtension.lean#L223 "CategoryTheory.Idempotents.karoubiUniversal"),
  `Mathlib.CategoryTheory.Idempotents.FunctorExtension`; the extension is at line 217
  and equivalence of restriction at lines 233–241.
