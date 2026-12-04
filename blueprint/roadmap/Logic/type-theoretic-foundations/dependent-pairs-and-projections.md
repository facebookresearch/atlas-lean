# Dependent pairs and projections

In the [intensional presentation](intensional-judgments-and-universes.md), let $A:\mathcal U_i$ and let $B(x):\mathcal U_i$ in context $x:A$. Then $S:=\sum_{x:A}B(x)$ is a type in $\mathcal U_i$. If $a:A$ and $b:B(a)$, the pair $(a,b)$ has type $S$. All these judgments may have a common ambient context.

**Dependent elimination.** Let $C(z)$ be a type in context $z:S$. Given a term $g(x,y):C((x,y))$ in context $x:A,\,y:B(x)$ and any $p:S$, induction on $p$ gives $\mathsf{ind}_{S}(C,g,p):C(p)$. It computes judgmentally on a pair: $\mathsf{ind}_{S}(C,g,(a,b))\equiv g(a,b)$, where the right side substitutes $a,b$ for $x,y$.

The first projection is induction with constant motive $A$ and branch $(x,y)\mapsto x$. The second uses the motive $z\mapsto B(\mathsf{pr}_1(z))$ and branch $(x,y)\mapsto y$; this is well typed because $\mathsf{pr}_1((x,y))\equiv x$. Hence $\mathsf{pr}_2(p):B(\mathsf{pr}_1(p))$, and on a pair the projections compute to its components. The projections are derived operations, not the primitive eliminator. This presentation postulates no judgmental η-rule for pairs.

## Depends on

- [Judgments and universes for intensional type theory](intensional-judgments-and-universes.md)
- [Dependent functions and application](dependent-functions-and-application.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.6 (projections by induction) and Appendix A.2.5 (formation, introduction, elimination, computation and the choice about judgmental uniqueness).
