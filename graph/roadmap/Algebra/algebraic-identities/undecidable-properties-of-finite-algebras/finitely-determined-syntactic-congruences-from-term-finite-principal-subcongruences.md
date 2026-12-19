# Term finite principal subcongruences give finitely determined syntactic congruences

Fix a finite type and a set $T_x$ of [terms](terms-of-a-first-order-language.md) in the variables $x, p_0, p_1, \ldots$ that contains $x$ and the terms $\omega(p_0, \ldots, p_{i-1}, x, p_{i+1}, \ldots, p_{n-1})$ for every basic operation $\omega$ of arity $n \ge 1$, and is closed under substituting a term of $T_x$ for $x$ in a term of $T_x$. For $F \subseteq T_x$, an [algebra](algebras-of-a-finite-type.md) $A$ and an [equivalence relation](../../../Order/ordered-sets/equivalence-relation.md) $\theta$ on $A$, let $\theta_F$ be the set of pairs $(a, b)$ with $(t(a, \bar e), t(b, \bar e)) \in \theta$ for all $t \in F$ and all parameters $\bar e$ from $A$, where $t(a, \bar e)$ is the [value](evaluation-of-first-order-terms.md) of $t$ at $x = a$. For $a, b \in A$ let $\theta^F(a, b)$ be the set of pairs $(c, d)$ for which there are $n \ge 0$, terms $t_0, \ldots, t_n \in F$, parameters $\bar e$ and $z_i, z_i'$ with $\{z_i, z_i'\} = \{a, b\}$ such that $c = t_0(z_0, \bar e)$, $t_i(z_i', \bar e) = t_{i+1}(z_{i+1}, \bar e)$ for $i < n$, and $t_n(z_n', \bar e) = d$. A class $\mathcal C$ of algebras of the type has *finitely determined syntactic congruences* if some finite $F \subseteq T_x$ has $\theta_F = \theta_{T_x}$ for every equivalence relation $\theta$ on every $A \in \mathcal C$, and *term finite principal subcongruences* if there are finite $F, G \subseteq T_x$ such that for all $A \in \mathcal C$ and $a \ne b$ in $A$ there are $c \ne d$ in $A$ with $(c, d) \in \theta^F(a, b)$ and $\operatorname{Cg}^A(c, d) = \theta^G(c, d)$, where $\operatorname{Cg}^A(c, d)$ is the [principal congruence](principal-congruences.md) of $(c, d)$. If $\mathcal C$ is closed under homomorphic images, then $\mathcal C$ has finitely determined syntactic congruences if and only if it has term finite principal subcongruences.

## Depends on

- [Algebras of a finite type](algebras-of-a-finite-type.md)
- [Terms of a first-order language](terms-of-a-first-order-language.md)
- [Evaluation of terms in a structure](evaluation-of-first-order-terms.md)
- [Equivalence relation](../../../Order/ordered-sets/equivalence-relation.md)
- [Principal congruences](principal-congruences.md)

## Proof depends on

None.

## Expansion

- Prove that a set $F \subseteq T_x$ has $\theta_F = \theta_{T_x}$ for every equivalence relation $\theta$ on every algebra of a class exactly when $\operatorname{Cg}^A(a, b) = \theta^F(a, b)$ for all $a, b$ in every algebra $A$ of the class (used without proof in Nurakunov and Stronkowski, 2018, Lemma 2.4, citing D. M. Clark, B. A. Davey, R. S. Freese and M. Jackson, "Standard topological algebras: syntactic and principal congruences and profiniteness", 2004, Lemma 2.3).
- Prove that $\theta_{T_x}$ is the largest congruence of $A$ contained in $\theta$ (used without proof in Nurakunov and Stronkowski, 2018, Section 2.2, citing D. M. Clark, B. A. Davey, R. S. Freese and M. Jackson, "Standard topological algebras: syntactic and principal congruences and profiniteness", 2004, Lemma 2.1).
- Prove that if a finite set $F \subseteq T_x$ has $\operatorname{Cg}^A(a, b) = \theta^F(a, b)$ for all $a, b$ in every algebra $A$ of a class, then the pair $F, F$ witnesses term finite principal subcongruences of the class (stated without proof in Nurakunov and Stronkowski, 2018, proof of Theorem 3.3).
- Prove that if $(a, b) \in \theta_F$ then $\theta^F(a, b) \subseteq \theta$ (stated without proof in Nurakunov and Stronkowski, 2018, Lemma 2.5).
- Prove that $(a, b) \in \theta_F$ if and only if the classes of $a$ and $b$ modulo $\theta_{T_x}$ are related by $(\theta/\theta_{T_x})_F$ in $A/\theta_{T_x}$ (Nurakunov and Stronkowski, 2018, Lemma 3.1).
- Prove that if a class of algebras is closed under homomorphic images and finite sets $F, G \subseteq T_x$ witness its term finite principal subcongruences, then the set of terms $s(t(x, \bar q), \bar p)$ with $s \in G$ and $t \in F$ witnesses its finitely determined syntactic congruences (Nurakunov and Stronkowski, 2018, Proposition 3.2).

## Sources

- Anvar M. Nurakunov and Michał M. Stronkowski, "Profiniteness in finitely generated varieties is undecidable", *The Journal of Symbolic Logic* 83 (2018), no. 4, 1566–1578, doi:10.1017/jsl.2017.89; read as arXiv:1712.09056v1, <https://arxiv.org/abs/1712.09056v1>: Section 2.2, Lemmas 2.4, 2.5 and 3.1, Proposition 3.2 and Theorem 3.3.
