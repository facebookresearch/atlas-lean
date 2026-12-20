# Determinacy of a query by views

A finite set of conjunctive views determines a conjunctive query when any two structures, finite or infinite, on which every view has the same answers also give the query the same answers.

**Setting.** A [schema](../conjunctive-queries/schema.md) $S$ is a finite set of relation names, which are natural numbers, each with an arity. A [conjunctive query with constants](../conjunctive-queries/query.md) $Q$ has a head, a tuple of terms, and a body, a list of atoms $R(t_1, \dots, t_m)$ with $R \in \mathbb{N}$, where each [term](../conjunctive-queries/term.md) is a variable or a constant, and constants are natural numbers. The query is [admissible over $S$](../conjunctive-queries/admissible.md) when its body has at least one atom, every head term is a variable (repetitions allowed) that occurs in some body atom, and every body atom names a relation of $S$ with that relation's arity; constants may occur in body atoms, and a Boolean query has the empty head.

A [structure](structure.md) $\mathbb{M}$ assigns to each relation name $R \in \mathbb{N}$ a set $\mathbb{M}(R)$, possibly infinite, of finite tuples of natural numbers, of any length; its domain is $\mathbb{N}$, and every constant $c$ denotes the natural number $c$ itself. An assignment $\sigma$ maps variables to natural numbers and is extended to constants by $\sigma(c) = c$. The [answers](struct-answers.md) $Q(\mathbb{M})$ of $Q$ on $\mathbb{M}$ are the tuples $(\sigma(u_1), \dots, \sigma(u_l))$, for the head $(u_1, \dots, u_l)$, over all assignments $\sigma$ with $(\sigma(t_1), \dots, \sigma(t_m)) \in \mathbb{M}(R)$ for every body atom $R(t_1, \dots, t_m)$.

**Definition.** Let $\mathcal{Q}$ be a finite set of conjunctive queries with constants (the views) and $Q_0$ a conjunctive query with constants, all admissible over $S$. Then $\mathcal{Q}$ *determines* $Q_0$ if for all structures $\mathbb{M}_1, \mathbb{M}_2$,

$$
\bigl(\forall Q \in \mathcal{Q}:\ Q(\mathbb{M}_1) = Q(\mathbb{M}_2)\bigr) \Rightarrow Q_0(\mathbb{M}_1) = Q_0(\mathbb{M}_2).
$$

The empty set of views is allowed; it determines $Q_0$ exactly when $Q_0$ has the same answers on every two structures.

## Remarks

The source's claims beyond the statement above. The source works with relational structures whose domain is any set containing the constants of the signature (Section II.A). It calls the version of determinacy in which the two structures may be infinite the unrestricted one, and contrasts it with [finite determinacy](../finite-determinacy-of-queries-by-views/finitely-determines.md), where both structures are finite (Section I.A); [the two notions differ for conjunctive queries](../finite-determinacy-of-queries-by-views/exists-finitely-determines-not-determine.md) (abstract, and Theorem 14 of Section VII with the remark after it). Section I defines the conjunctive query finite determinacy problem, which [Finite determinacy of conjunctive queries is undecidable](finite-determinacy-of-cqs-is-undecidable.md) states. Section I notes that what it calls determinacy is losslessness under the exact view assumption in the terminology of Calvanese, De Giacomo, Lenzerini and Vardi.

## Sources

- Tomasz Gogacz and Jerzy Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite Determinacy Is Undecidable", Proceedings of the 35th ACM SIGMOD-SIGACT-SIGAI Symposium on Principles of Database Systems (PODS 2016), pp. 121–134, 2016, <https://doi.org/10.1145/2902251.2902288>; the definition of CQfDP in Section I, the finite and unrestricted variants in Section I.A, the conventions on structures and constants in Section II.A ("Basic notions") and Theorem 14 of Section VII ("A separating example") of arXiv:1512.01681v1 (sections numbered I, II, ...), <https://arxiv.org/abs/1512.01681v1>.
