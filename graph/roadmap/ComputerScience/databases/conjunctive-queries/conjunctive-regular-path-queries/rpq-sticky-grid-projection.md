# A sticky ruleset realizes the binary grid by projection

Keep the first four rules of $\mathcal R_{\mathrm{grid}}$, in their displayed order, and replace its last six rules by the following. Use the same bodies $H$ and $V$ as in the binary construction, and read each new head and body predicate with the displayed arity. Every variable in a replacement rule is universally quantified.

$$
\begin{aligned}
H(x,x',y,z,z')&\to\mathrm{IncX}(z,z',x,x',y),\\
V(x,y,y',z,z')&\to\mathrm{IncY}(z,z',x,y,y'),\\
\mathrm{IncX}(z,z',u,v,t)&\to\mathrm{DecX}(z',z,u,v,t),\\
\mathrm{IncY}(z,z',u,v,t)&\to\mathrm{DecY}(z',z,u,v,t),\\
\mathrm{XCoord}(z,x)\land\mathrm{Zero}(x)&\to\mathrm{XZero}(z,z,x),\\
\mathrm{YCoord}(z,y)\land\mathrm{Zero}(y)&\to\mathrm{YZero}(z,z,y).
\end{aligned}
$$

The resulting ruleset is sticky: there is a choice of marked argument positions for each predicate such that, in every rule, any variable that occurs at least twice in the body or occurs in a marked body position also occurs in a marked head position. In its Skolem chase from $D_{\mathrm{grid}}$, interpret each of the six displayed path predicates as a binary edge label by discarding all arguments after the second. Identifying grid vertices by their coordinate pairs, the resulting labeled graph is exactly the graph of the six binary path predicates in $\operatorname{Ch}(D_{\mathrm{grid}},\mathcal R_{\mathrm{grid}})$. Equivalently, the projected labels can be materialized by adding one rule $P(u,v,w_3,\ldots,w_k)\to P_{\mathrm{bin}}(u,v)$ for each of the six path predicates $P$ of arity $k$, with distinct variables in the rule body and distinct fresh binary head symbols that occur in no rule body.

## Depends on

- [The fixed grid ruleset for the regular path query reduction](rpq-grid-ruleset.md)
- [Regular path query entailment under existential rules](regular-path-queries-under-existential-rules.md)

## Proof depends on

None.

## Sources

- Piotr Ostropolski-Nalewaja and Sebastian Rudolph, "The Sticky Path to Expressive Querying: Decidability of Navigational Queries under Existential Rules", KR 2024, doi:10.24963/kr.2024/54; arXiv:2407.14384v1, Section 2.3, Definition 4, p. 6, and Sections 5.1–5.2, proof of Theorem 38 and the projection rules, pp. 19–20.
