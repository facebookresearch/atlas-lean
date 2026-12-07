# Houdini returns the greatest inductive subset of its candidates

For a loop and finite family $C$ of candidate names, let $K$ be the exact round operator and $A_0=C$, $A_{n+1}=K(A_n)$. With $A_*=A_{|C|}$, the result has this contract:

$$
A_*\subseteq C,\qquad K(A_*)=A_*,\qquad
\forall B\subseteq C.\ K(B)=B\Rightarrow B\subseteq A_*.
$$

Since fixed subsets are exactly those with inductive conjunctions, this is a **greatest** subset, not just one to which no candidate can be added. Its conjunction entails every other inductive conjunction drawn from $C$. This need not prove an arbitrary safety property and is not a completeness claim about a checker that returns “unknown”.

## Depends on

- [Inductiveness of a candidate conjunction](candidate-conjunction.md)
- [Eliminating refuted candidates](elimination.md)

## Proof depends on

Take the finite type to be the candidate names in $C$, not the stores. By the definition of the filter, membership in $K(A)$ requires membership in $A$, so $K(A)\subseteq A$. If $A\subseteq B$ and $i\in K(A)$, then $i\in B$ and the initiation test for $i$ is unchanged. For preservation, any starting store satisfying $J_B$ also satisfies $J_A$. Hence every guarded step that must be checked for $i$ under $B$ was already checked under $A$, so $i\in K(B)$. This proves monotonicity.

A subset $B$ is fixed precisely when every $i\in B$ passes both tests. Taking their conjunction gives initiation and preservation of $J_B$, and projecting those two obligations onto each $i$ proves the converse. This includes $B=\varnothing$.

- [Finite iteration from the whole type reaches a fixed point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/gfp-fin-fixed.md) now gives $K(A_*)=A_*$, since $A_*=K^{|C|}(C)$. Each unequal round strictly reduces cardinality, so the first equality is reached after at most $|C|$ strict reductions. The first-equality algorithm returns $A_*$: once equality holds, all later iterates agree.
- [Every post-fixed point lies in the finite greatest fixed point](../../../../../Order/fixed-points-domain-theory/least-and-greatest-fixed-points-on-finite-sets/le-gfp-fin.md) applies to each fixed $B$, since $B=K(B)$ implies $B\subseteq K(B)$. Thus $B\subseteq A_*$; contraction also gives $A_*\subseteq C$.

## Sources

- Cormac Flanagan, Rajeev Joshi and K. Rustan M. Leino, [*Annotation Inference for Modular Checkers*](https://rjoshi.org/bio/papers/IPL2001.pdf), *Information Processing Letters* (2001), §§1–2: the checker properties and specification (AA0)–(AA2) of the greatest valid subset of a finite candidate set.
- Işıl Dillig, [*Invariant Inference: Part II*](https://www.cs.utexas.edu/~isil/cs389L/houdini-6up.pdf), UT Austin CS 389L, slides 6–9 (“The Checking Algorithm” and “A Nice Property”), especially the maximal-subset argument on slide 9.
