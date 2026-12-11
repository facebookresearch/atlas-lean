# Étale-local representability bootstrap for algebraic spaces

An fppf sheaf $F$ on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ that admits a surjective étale transformation from a scheme or algebraic space (representable by schemes or by algebraic spaces) is itself an algebraic space over $S$, without assuming representability of its diagonal separately.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $F$ be a sheaf of sets on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

**Lemma (Bootstrap for algebraic spaces).**

1. (**Scheme cover representable by schemes, `Tag 0BGQ`**) If there exists a scheme $U \in \operatorname{Ob}((\mathrm{Sch}/S)_{\mathrm{fppf}})$ and a transformation $U \to F$ that is representable by schemes, surjective, and étale, then $F$ is an algebraic space over $S$.
2. (**Algebraic-space cover representable by schemes, `Tag 0BGR`**) If there exists an algebraic space $G$ over $S$ and a transformation $G \to F$ that is representable by schemes, surjective, and étale, then $F$ is an algebraic space over $S$.
3. (**Algebraic-space cover representable by algebraic spaces, `Tag 03Y3`**) More generally, if there exists an algebraic space $X$ over $S$ and a transformation $X \to F$ that is representable by algebraic spaces, surjective, and étale, then $F$ is an algebraic space over $S$.

Consequently, being an algebraic space is étale-local on the target, and the diagonal condition in the definition of an algebraic space can be deduced from a representable étale covering.

## Depends on

- [Quotient of an étale equivalence relation is an algebraic space](quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)

## Proof depends on

- [Quotient of an étale equivalence relation is an algebraic space](quotient-of-an-etale-equivalence-relation-is-an-algebraic-space.md)
- [Étale equivalence relation presentation of an algebraic space](etale-equivalence-relation-presentation-of-an-algebraic-space.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 0BGQ](https://stacks.math.columbia.edu/tag/0BGQ)), Lemma ([Tag 0BGR](https://stacks.math.columbia.edu/tag/0BGR)), and Theorem ([Tag 03Y3](https://stacks.math.columbia.edu/tag/03Y3)).
