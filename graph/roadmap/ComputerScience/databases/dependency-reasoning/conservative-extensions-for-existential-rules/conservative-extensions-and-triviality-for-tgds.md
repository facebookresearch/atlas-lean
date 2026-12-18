# Conservative extensions and triviality for tuple-generating dependencies

Definitions of linear, guarded and frontier-one tuple-generating dependencies, the fair restricted chase, database-preserving schema homomorphisms and homomorphism limits, and the hom-conservativity, CQ-conservativity and triviality decision problems with respect to a data schema and a query schema.

**Instances and databases.** Fix pairwise disjoint countably infinite sets of relation symbols (each with a positive integer arity $\mathrm{ar}(R) \ge 1$), *constants* $\mathbf{C}$, *nulls* $\mathbf{N}$ and *variables* $\mathbf{V}$. A *schema* $\Sigma$ is a finite set of relation symbols. A *$\Sigma$-fact* is an expression $R(\bar{c})$ where $R \in \Sigma$ and $\bar{c} \in (\mathbf{C} \cup \mathbf{N})^{\mathrm{ar}(R)}$. A *$\Sigma$-instance* is a possibly infinite set of $\Sigma$-facts, and a *$\Sigma$-database* is a finite $\Sigma$-instance whose facts use only elements of $\mathbf{C}$. For an instance $I$, write $\mathrm{adom}(I) \subseteq \mathbf{C} \cup \mathbf{N}$ for its *active domain* (the set of constants and nulls occurring in facts of $I$) and $I|_\Sigma$ for its restriction to facts with relation symbol in $\Sigma$. An *induced subinstance* of an instance $I$ is the set of all facts of $I$ whose entries lie in a subset $A \subseteq \mathrm{adom}(I)$.

**Homomorphisms and homomorphism limits.** For a schema $\Sigma$ and instances $I_1, I_2$, a *database-preserving $\Sigma$-homomorphism* from $I_1$ to $I_2$ is a function $h \colon \mathrm{adom}(I_1|_\Sigma) \to \mathrm{adom}(I_2)$ that is the identity on $\mathrm{adom}(I_1|_\Sigma) \cap \mathbf{C}$ and satisfies $R(h(\bar{c})) \in I_2$ for every $R(\bar{c}) \in I_1|_\Sigma$ (where $h$ acts componentwise on tuples). Write $I_1 \to_\Sigma I_2$ when such a homomorphism exists. For an integer $n \ge 0$, write $I_1 \to^n_\Sigma I_2$ if every induced subinstance $I$ of $I_1|_\Sigma$ with $|\mathrm{adom}(I)| \le n$ satisfies $I \to_\Sigma I_2$, and write $I_1 \to^{\lim}_\Sigma I_2$ if $I_1 \to^n_\Sigma I_2$ holds for all $n \ge 1$.

**Conjunctive queries.** A *conjunctive query* (CQ) over a schema $\Sigma$ is a formula $q(\bar{x}) = \exists \bar{y}\,\phi(\bar{x}, \bar{y})$, where $\bar{x}$ and $\bar{y}$ are tuples of variables from $\mathbf{V}$, $\phi$ is a finite set of relational atoms $R(\bar{z})$ with $R \in \Sigma$ and $|\bar{z}| = \mathrm{ar}(R)$, and every variable of $\bar{x}$ occurs in $\phi$. Its *canonical database* $D_q$ views the variables of $\phi$ as elements and its atoms as facts. A *homomorphism* from $q$ to an instance $I$ is a map $h$ from the variables of $\phi$ to $\mathrm{adom}(I)$ sending every atom $R(\bar{z})$ of $\phi$ to a fact $R(h(\bar{z})) \in I$. A tuple $\bar{c} \in \mathrm{adom}(I)^{|\bar{x}|}$ is an *answer* to $q$ on $I$ if some homomorphism $h$ from $q$ to $I$ satisfies $h(\bar{x}) = \bar{c}$; $q(I)$ denotes the set of all answers to $q$ on $I$.

**TGDs and fragments.** A *tuple-generating dependency* (TGD) is a first-order sentence

$$
\forall \bar{x}\,\forall \bar{y}\,\bigl(\phi(\bar{x}, \bar{y}) \to \exists \bar{z}\,\psi(\bar{x}, \bar{z})\bigr),
$$

where $\phi(\bar{x}, \bar{y})$ (the *body*) and $\psi(\bar{x}, \bar{z})$ (the *head*) are finite conjunctions of relational atoms over variables, $\psi$ is nonempty, $\bar{x}$ consists of the *frontier variables* shared by body and head, and $\phi$ may be empty (logical truth). An instance $I$ *satisfies* a TGD $\vartheta$, written $I \models \vartheta$, if every assignment of $\bar{x}, \bar{y}$ in $\mathrm{adom}(I)$ sending all atoms of $\phi$ into $I$ extends to an assignment of $\bar{z}$ in $\mathrm{adom}(I)$ sending all atoms of $\psi$ into $I$; $I$ is a *model* of a set $T$ of TGDs ($I \models T$) if $I \models \vartheta$ for every $\vartheta \in T$. A TGD is *guarded* if its body is empty or contains a guard atom holding all variables of the body; it is *linear* if its body contains at most one atom; it is *frontier-one* if $\bar{x}$ has length $1$.

**Restricted chase and query answers.** Given an instance $I$ and a set $T$ of TGDs, a TGD $\phi(\bar{x}, \bar{y}) \to \exists \bar{z}\,\psi(\bar{x}, \bar{z})$ in $T$ is *applicable* at a tuple $\bar{c}$ in $I$ if $\phi(\bar{c}, \bar{c}') \subseteq I$ for some tuple $\bar{c}'$ and no homomorphism from $\psi(\bar{x}, \bar{z})$ to $I$ maps $\bar{x}$ to $\bar{c}$. Applying it yields $I \cup \psi(\bar{c}, \bar{c}'')$, where $\bar{c}''$ assigns each variable of $\bar{z}$ a distinct fresh null from $\mathbf{N}$ not occurring in $I$. A *restricted chase sequence* for $I$ with $T$ is a finite or infinite sequence $I_0 = I, I_1, \dots$ in which each $I_{i+1}$ comes from $I_i$ by one chase step; its *result* is $\bigcup_{i \ge 0} I_i$. The sequence is *fair* if whenever a TGD of $T$ is applicable at $\bar{c}$ in some $I_i$, there is $j \ge i$ in which it is no longer applicable at $\bar{c}$ in $I_j$. Fix one fair restricted chase result and denote it by $\mathrm{chase}_T(I)$. For a database $D$, a set $T$ of TGDs and a CQ $q(\bar{x})$, the *evaluation of $q$ on $D$ with respect to $T$*, denoted $q_T(D)$, is the set of tuples $\bar{c} \in \mathrm{adom}(D)^{|\bar{x}|}$ such that $\bar{c} \in q(J)$ for every model $J$ of $T$ with $D \subseteq J$.

**Conservative extensions and triviality.** Let $T_1, T_2$ be sets of TGDs and let $\Sigma_D$ (the *data schema*) and $\Sigma_Q$ (the *query schema*) be schemas.

- $T_2$ is *$\Sigma_D, \Sigma_Q$-hom-conservative over $T_1$*, written $T_1 \models^{\mathrm{hom}}_{\Sigma_D, \Sigma_Q} T_2$, if $\mathrm{chase}_{T_2}(D) \to_{\Sigma_Q} \mathrm{chase}_{T_1}(D)$ for every $\Sigma_D$-database $D$.
- $T_2$ is *$\Sigma_D, \Sigma_Q$-CQ-conservative over $T_1$*, written $T_1 \models^{\mathrm{CQ}}_{\Sigma_D, \Sigma_Q} T_2$, if $q_{T_2}(D) \subseteq q_{T_1}(D)$ for every $\Sigma_D$-database $D$ and every CQ $q$ over $\Sigma_Q$.
- $T_1$ is *$\Sigma_D, \Sigma_Q$-hom-trivial* if $T_1$ is $\Sigma_D, \Sigma_Q$-hom-conservative over the empty set $\emptyset$ of TGDs, and *$\Sigma_D, \Sigma_Q$-CQ-trivial* if $T_1$ is $\Sigma_D, \Sigma_Q$-CQ-conservative over $\emptyset$.

For a class $\mathcal{C}$ of TGDs, the decision problem *hom-conservativity for $\mathcal{C}$* takes finite sets $T_1, T_2 \subseteq \mathcal{C}$ and finite schemas $\Sigma_D, \Sigma_Q$ and asks whether $T_1 \models^{\mathrm{hom}}_{\Sigma_D, \Sigma_Q} T_2$; *CQ-conservativity for $\mathcal{C}$* asks whether $T_1 \models^{\mathrm{CQ}}_{\Sigma_D, \Sigma_Q} T_2$; *hom-triviality* (respectively, *CQ-triviality*) *for $\mathcal{C}$* takes a finite set $T \subseteq \mathcal{C}$ and finite schemas $\Sigma_D, \Sigma_Q$ and asks whether $T$ is $\Sigma_D, \Sigma_Q$-hom-trivial (respectively, $\Sigma_D, \Sigma_Q$-CQ-trivial).

## Depends on

- [Tuple- and equality-generating dependencies and the chase](../../dependencies-and-the-chase/tuple-and-equality-generating-dependencies-and-the-chase.md)
- [Answers of a conjunctive query](../../conjunctive-queries/answers-of-a-conjunctive-query.md)
- [Guarded and weakly guarded tuple-generating dependencies](../guarded-tgds/guarded-and-weakly-guarded-tgds.md)

## Proof depends on

None.

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 2 (pp. 196–197) and Section 3 (Definition 1, homomorphism limits and decision problems, p. 197); also read in the full version arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Sections 2 and 3 and Appendix A.
