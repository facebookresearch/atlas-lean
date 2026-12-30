# The reflexive transitive closure of an arithmetical relation is arithmetical

If one step between tuples of integers can be described by a formula of first-order arithmetic, then so can any finite number of steps.

**Setting.** Let $\mathcal N$ be the [language of first-order arithmetic interpreted in $\mathbb Z$](first-order-arithmetic-as-an-assertion-language.md). A relation $S\subseteq\mathbb Z^m$ is *arithmetical* if some formula of $\mathcal N$ with free variables among $m$ distinct variables holds exactly when the values of these variables form a tuple in $S$. For $k\ge1$, a binary relation on $\mathbb Z^k$ is read as a subset of $\mathbb Z^{2k}$. The [reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md) $R^*$ of such a relation $R$ holds of $(d,e)$ when there are $m\ge0$ and $y^{(0)},\dots,y^{(m)}\in\mathbb Z^k$ with $y^{(0)}=d$, $y^{(m)}=e$ and $R(y^{(i)},y^{(i+1)})$ for all $i < m$.

**Lemma.** Let $k\ge1$. If a binary relation $R$ on $\mathbb Z^k$ is arithmetical, then $R^*$ is arithmetical.

## Depends on

- [First-order arithmetic as an assertion language](first-order-arithmetic-as-an-assertion-language.md)
- [Definition of reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md)

## Proof depends on

- [Uniform arithmetic decoding of finite integer lists](uniform-arithmetic-decoding-of-finite-integer-lists.md)

## Expansion

- A formula of $\mathcal N$ saying that natural numbers $a_1,\dots,a_k$ and $b_1,\dots,b_k$ decode, at the index $i$, the tuple $y\in\mathbb Z^k$, and the uniqueness of this tuple.
- The formula for $R^*$ that quantifies over the length $m$ of a chain and over codes of its $k$ coordinate sequences.
- Both directions of the equivalence between this formula and the existence of a chain, including the chain of length $m=0$.

## Sources

The lemma is derived here. The reference is background on the use of the coding for while loops.

- G. Winskel, *The Formal Semantics of Programming Languages: An Introduction*, MIT Press, 1993, §7.2 (not read; unverified): the case of while loops in the proof that the assertion language of IMP is expressive, where the states of a loop run are coded with the $\beta$ predicate.
