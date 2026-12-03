# Identity types and reflexivity

In the [intensional presentation](intensional-judgments-and-universes.md), if $A:\mathcal U_i$ and $a,b:A$, then $a=_A b$ is a type in $\mathcal U_i$. Reflexivity introduces $\mathsf{refl}_a:a=_A a$. A term $p:a=_A b$ witnesses propositional equality; it is not a rule for concluding the judgmental equality $a\equiv b$.

The primitive eliminator allows **both** endpoints to vary. Let $C(x,y,p)$ be a type in context $x:A,\,y:A,\,p:x=_A y$. If $d(z):C(z,z,\mathsf{refl}_z)$ for $z:A$, then for $a,b:A$ and $q:a=_A b$ the eliminator gives $\mathsf{ind}(C,d,a,b,q):C(a,b,q)$. Its computation rule is judgmental: $\mathsf{ind}(C,d,a,a,\mathsf{refl}_a)\equiv d(a)$. This is a rule about an object-language identity type, not an assertion that its inhabitants are proof-irrelevant.

## Depends on

- [Judgments and universes for intensional type theory](intensional-judgments-and-universes.md)

## Proof depends on

None.

## Sources

- The Univalent Foundations Program, [*Homotopy Type Theory: Univalent Foundations of Mathematics*](https://homotopytypetheory.org/book/), first edition (2013), §1.12.1 and Appendix A.2.10, rules for identity formation, introduction, elimination and computation.
