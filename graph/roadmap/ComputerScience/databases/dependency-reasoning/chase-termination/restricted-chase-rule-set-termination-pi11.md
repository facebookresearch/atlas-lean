# Universal restricted chase termination of rule sets is Π¹₁-complete

Deciding whether a finite set of existential rules has only finite fair restricted chase sequences on every database is complete for the class $\Pi^1_1$ of the analytical hierarchy.

**Theorem.** The class $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ of finite rule sets $R$ such that, for every database $D$, every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R, D \rangle$ is finite, coded by natural numbers, is $\Pi^1_1$-complete under computable many-one reductions: it lies in $\Pi^1_1$, and for every set $A \subseteq \mathbb N$ in $\Pi^1_1$ there is a total computable function $f$ such that $x \in A$ exactly when $f(x)$ codes a rule set in $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$. The reductions need not be injective, unlike those in the completeness notion of the page on the analytical hierarchy.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), for many-one reductions

## Proof depends on

- [Universal restricted chase termination of rule sets lies in Π¹₁](rule-set-termination-is-in-pi11.md)
- [Universal restricted chase termination of rule sets is Π¹₁-hard](rule-set-termination-is-pi11-hard.md)

## Remarks

The source's claims beyond the statement above. The source reports that the theorem contradicts an earlier published claim that $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ is $\Pi^0_2$-complete, whose upper bound rested on the assumption that universal termination of knowledge bases is recursively enumerable (Section 3, "Related Work"). It also replaces fairness by a stronger condition: a chase derivation is a *breadth-first chase sequence* if every trigger loaded for a fact set $F_i$ of it is obsolete for some $F_j$ with $i \le j \le i + k$, where $k$ is the number of triggers that are loaded and not obsolete for $F_i$ (Definition 32). For these sequences it shows that universal termination of knowledge bases is recursively enumerable and universal termination of rule sets is in $\Pi^0_2$ (Theorem 34). Its proof decides the condition on finite prefixes: given a knowledge base, it computes for $i = 2, 3, \dots$ the chase derivations of length $i$ that extend a surviving one of length $i - 1$, discards those with an index $k \le i$ and a trigger loaded for $F_k$, not obsolete for $F_i$, with $i - k$ larger than the number of triggers loaded and not obsolete for $F_k$, and accepts when none is left; each test looks only at the finite prefix. For rule sets it semi-decides non-membership with an oracle for the class of knowledge bases: it enumerates the databases and accepts when the oracle rejects one of them.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Theorem 23 in Section 5 ("Rule set termination") with Lemmas 24 and 25, the discussion in Section 3 ("Related Work"), and Definition 32 and Theorem 34 with its proof in Section 6 ("An Alternative to Fairness to Simplify Restricted Chase Termination"), in the numbering of that version.
