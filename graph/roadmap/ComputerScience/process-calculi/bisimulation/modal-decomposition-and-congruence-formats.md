# Bloom–Fokkink–van Glabbeek: precongruence formats by modal decomposition

Bloom, Fokkink and van Glabbeek gave syntactic formats of transition system specifications under which the ready trace, readiness, failure trace and failure preorders are precongruences, proving them by decomposing modal observations along derived rules.

**Theorem (Bloom–Fokkink–van Glabbeek, 2004).** Fix a set $A$ of actions and a signature $\Sigma$. A transition system specification (TSS) $P$ is standard if its rules have positive conclusions; its meaning is the (in general three-valued) set of closed literals $t \xrightarrow{a} t'$ and $t \not\xrightarrow{a}$ that have well-supported proofs from $P$, and the induced preorders are defined through the satisfaction relation $\models_P$ of ready simulation observations (built from $\top$, $a\varphi$, the refusal $\tilde a$ and arbitrary conjunctions) under this meaning. The formats are as follows.

- An ntytt rule has premises whose positive right-hand sides are distinct variables not occurring in the source. It is ntyft if its source is $f(x_1, \dots, x_n)$ with distinct variables, and ntyxt if its source is a variable. It has no lookahead if no right-hand side of a positive premise occurs in a left-hand side of a premise.
- $P$ is in ready simulation format if all its rules are ntyft or ntyxt rules without lookahead.
- An occurrence of a variable is propagated if it is in the target, or in the left-hand side of a positive premise whose right-hand side occurs in the target. It is polled if it is in the left-hand side of a premise whose right-hand side (if any) does not occur in the target.
- For a predicate $\Lambda$ declaring each argument position $(f, i)$ liquid or frozen, a variable is $\Lambda$-floating if it is the right-hand side of a positive premise, or occurs exactly once in the source and at a $\Lambda$-liquid position (one not inside a frozen argument).
- A rule is $\Lambda$-ready trace safe if it has no lookahead and every $\Lambda$-floating variable has at most one propagated occurrence, which is at a $\Lambda$-liquid position. It is $\Lambda$-readiness safe if moreover no $\Lambda$-floating variable has both propagated and polled occurrences. It is $\Lambda$-failure trace safe if moreover every $\Lambda$-floating variable has at most one polled occurrence, which is at a $\Lambda$-liquid position in a positive premise.
- $P$ is in ready trace, readiness or failure trace format if it is in ntyft/ntyxt format and all its rules are, respectively, $\Lambda$-ready trace safe, $\Lambda$-readiness safe or $\Lambda$-failure trace safe for one common $\Lambda$.

Then, for every standard TSS $P$ (complete or not):

1. if $P$ is in ready simulation format, the ready simulation preorder induced by $P$ is a precongruence;
2. if $P$ is in ready trace format, the ready trace preorder induced by $P$ is a precongruence;
3. if $P$ is in readiness format, the readiness preorder induced by $P$ is a precongruence;
4. if $P$ is in failure trace format, the failure trace and failure preorders induced by $P$ are precongruences.

The formats are ordered by generality, each more liberal than the next: ready simulation, ready trace, readiness, failure trace, and de Simone's format. The counterexamples in the paper show that each restriction is needed.

## Expansion

The proof, for $P$ in ready simulation format, first replaces well-supported provability by ordinary provability. Definition 29 converts $P$ into ntyft format without lookahead, then decent ntyft, decent xynft and decent uniform xynft format, and finally adds, for every function symbol $f$ and action $a$, the rules with negative conclusion $f(\vec x) \not\xrightarrow{a}$ that are derivable by the construction of Definition 27; the resulting TSS $P^+$ is in decent ntyft format but is in general not standard, because of these negative conclusions, and the formats are extended to such TSSs in Definition 23. Corollary 3 states the bridge exactly: for every closed literal $\alpha$, positive or negative, $P^+ \vdash \alpha$ (ordinary provability) if and only if $P \vdash_{ws} \alpha$ (well-supported provability); moreover $P^+$ inherits the ready trace, readiness or failure trace format of $P$. This step is what turns negative evidence available only through well-supported proofs into ordinary derivations: with a single constant $c$, an action $a$ and no rules, $c \not\xrightarrow{a}$ has a well-supported proof from $P$ but no ordinary derivation from $P$, whereas it is derivable from $P^+$.

A $P$-ruloid is a decent nxytt rule irredundantly provable from $P^+$ (Definition 30). Lemma 13 states: for a term $t$, a closed substitution $\sigma$ and a closed term $t'$, $P \vdash_{ws} \sigma(t) \not\xrightarrow{a}$ (respectively $P \vdash_{ws} \sigma(t) \xrightarrow{a} t'$) holds if and only if there are a $P$-ruloid with premises $H$ and conclusion $t \not\xrightarrow{a}$ (respectively $t \xrightarrow{a} u$) and a closed substitution $\sigma'$ with $P \vdash_{ws} \sigma'(H)$, $\sigma'(t) = \sigma(t)$ and, in the positive case, $\sigma'(u) = t'$. Using ruloids, each term $t$ and observation $\varphi$ of the ready simulation logic is assigned a set $t^{-1}(\varphi)$ of maps from variables to observations (Definition 31). The modal decomposition lemma (Lemma 14) states that $\sigma(t) \models_P \varphi$ holds if and only if $\sigma(x) \models_P \psi(x)$ for all $x \in \mathrm{var}(t)$, for some $\psi \in t^{-1}(\varphi)$.

The preservation step is stated for the conjunction-closed fragments. For each notion $N$, let $\mathbb O^{\wedge}_N$ consist of all conjunctions $\bigwedge_{i \in I} \varphi_i$ of formulas $\varphi_i$ of the characterizing fragment $\mathbb O_N$, and $O^{\wedge}_N(p)$ the set of those satisfied by $p$; then $p \sqsubseteq_N q$ if and only if $O^{\wedge}_N(p) \subseteq O^{\wedge}_N(q)$ (Theorem 1, Definition 7 and Corollary 1). Lemma 16 shows that if $P$ is in ready trace, readiness or failure trace format and $\varphi \in \mathbb O^{\wedge}_N$ for the corresponding $N$ (failure trace format also covering the failure fragment), then every $\psi(x)$ with $\psi \in t^{-1}(\varphi)$ lies in $\mathbb O^{\wedge}_N$; Lemma 15 treats the floating variables first. Corollary 5 then derives precongruence: if $O^{\wedge}_N(\sigma(x)) \subseteq O^{\wedge}_N(\sigma'(x))$ for all $x \in \mathrm{var}(t)$, then any $\varphi \in O^{\wedge}_N(\sigma(t))$ decomposes by Lemma 14 into observations $\psi(x) \in O^{\wedge}_N(\sigma(x)) \subseteq O^{\wedge}_N(\sigma'(x))$, and Lemma 14 again gives $\sigma'(t) \models_P \varphi$.

The decomposition requires the format restrictions. In particular, a rule such as $f(c) \xrightarrow{a} z$, whose source contains two function symbols, is not ntyft. Such a rule can distinguish bisimilar arguments $c, d$, so no decomposition into observations of the arguments exists for it. The extension of modal decomposition to ntyft/ntyxt specifications with lookahead is later work and is not part of this theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- Standard TSSs with negative premises, well-supported proofs and their three-valued meaning; ntytt, ntyft, ntyxt, no-lookahead and decent rules.
- TSSs with rules that have negative conclusions, ordinary provability for them, and the formats extended to such TSSs (Definition 23).
- The construction of $P^+$ (Definitions 27 and 29) and the bridge of Corollary 3: $P^+ \vdash \alpha$ if and only if $P \vdash_{ws} \alpha$ for every closed literal $\alpha$, with preservation of the formats.
- Irredundant provability and the ruloid lemma (Definition 30, Lemma 13), stated with well-supported provability of the instantiated premises and matching of the instantiated source and target.
- The modal decomposition lemma (Lemma 14), the conjunction-closed fragments $\mathbb O^{\wedge}_N$ with the characterizations of Theorem 1 and Corollary 1, and the preservation Lemmas 15 and 16.

## Depends on

- [Hennessy–Milner logic](../hennessy-milner-logic/hennessy-milner-logic.md)
- [Groote–Vaandrager: the tyft/tyxt congruence format](tyft-tyxt-congruence-format.md)

## Proof depends on

- [Hennessy–Milner logic](../hennessy-milner-logic/hennessy-milner-logic.md)
- [Groote–Vaandrager: the tyft/tyxt congruence format](tyft-tyxt-congruence-format.md)

## Sources

- B. Bloom, W. J. Fokkink and R. J. van Glabbeek, "Precongruence formats for decorated trace semantics", *ACM Transactions on Computational Logic* 5(1) (2004), 26–78, [https://doi.org/10.1145/963927.963929](https://doi.org/10.1145/963927.963929). Numbering below follows the author version, arXiv cs/0204039: Definitions 16–22 (formats), Theorems 4–7 (precongruence results), Theorem 1, Definition 7 and Corollary 1 (conjunction-closed characterizations), Definitions 23, 27 and 29 and Corollary 3 (the TSS $P^+$ and the bridge to ordinary provability), Definition 30 and Lemma 13 (ruloids), Definition 31 and Lemma 14 (modal decomposition), Lemmas 15 and 16 (preservation of fragments), Corollary 5 (precongruence).
