# Replacing identical propositions in a formula context

An SCI identity lets us replace one occurrence inside a larger formula without changing even its denotation. A material biconditional promises only agreement in truth. The difference matters when the surrounding formula itself asks an identity question.

**Theorem.** Let $C[-]$ be a formula tree with exactly one distinguished hole; its other leaves and subtrees are fixed. For all SCI models $M$, assignments $v$ and formulas $A,B$,

$$
 v(A)=v(B)\quad\Longrightarrow\quad v(C[A])=v(C[B]).
$$

Thus $(A\equiv B)\to(C[A]\equiv C[B])$ is valid. In particular $(A\equiv B)\to(A\leftrightarrow B)$ is valid: if the antecedent is designated, its arguments have one denotation, hence one status; both material implications are then designated. If the antecedent is not designated, the implication is designated anyway.

**Proof by induction on the context.** At the hole the conclusion is the hypothesis. If $C=\neg H$, apply the same unary function $n$ to the equal values given by the induction hypothesis for $H$. If $C=H\mathbin{\#}E$, with $\#\in\{\to,\equiv\}$, the left input is equal by induction and the right input is the fixed $v(E)$; the corresponding function $i$ or $e$ therefore gives equal outputs. For $C=E\mathbin{\#}H$, hold the left input fixed instead. This exhausts the grammar, including both argument positions of identity. Abbreviated connectives are expanded first; if expansion repeats an occurrence, replace its copies one at a time.

**Where a classical replacement stops.** Within an identity-free context, equal input *statuses* suffice for equal output statuses, by induction using the first two model clauses. At $C[-]=([-]\equiv p)$, however, the output tests equality to $v(p)$, not membership in $D$. Try replacing $p$ by $\neg\neg p$ there before opening the [worked countermodel](sci-three-denotations.md). This use of a hole is different from a uniform substitution, which replaces each occurrence of an atom throughout a formula or axiom scheme.

## Depends on

- [SCI formulas and denotations](sci-denotations.md)

## Proof depends on

- [SCI formulas and denotations](sci-denotations.md)

## Sources

- Golińska-Pilarek and Welle, [*Deduction in Non-Fregean Propositional Logic SCI*](https://www.mdpi.com/2075-1680/8/4/115), §2, Proposition 1 (replacement preserves denotation).

- Golińska-Pilarek, Huuskonen and Zawidzki, [CADE-28 (2021)](https://doi.org/10.1007/978-3-030-79876-5_3), [arXiv:2104.14697v1](https://arxiv.org/abs/2104.14697), §2, identity schemes (4)–(8), semantic clauses (1)–(3) and the replacement discussion after Example 1. The induction spells out the compositional argument.
