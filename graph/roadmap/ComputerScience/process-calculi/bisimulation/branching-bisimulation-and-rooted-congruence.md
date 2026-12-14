# van Glabbeek–Weijland: branching bisimulation

Branching bisimulation abstracts from silent steps while preserving the branching structure they pass through; its rooted version is a congruence for choice and sequential composition, axiomatized on finite terms by one extra silent-step law.

**Theorem (van Glabbeek and Weijland, 1996).** Let a labelled transition system have labels $A \cup \{\tau\}$, with $\tau \notin A$ the silent action, and write $s \Rightarrow s'$ for a possibly empty sequence of $\tau$-steps. A *branching bisimulation* is a symmetric relation $R$ on states such that whenever $s \mathrel{R} t$ and $s \xrightarrow{\alpha} s'$ with $\alpha \in A \cup \{\tau\}$, either $\alpha = \tau$ and $s' \mathrel{R} t$, or there are $t \Rightarrow t_1 \xrightarrow{\alpha} t'$ with $s \mathrel{R} t_1$ and $s' \mathrel{R} t'$. *Branching bisimilarity* $\leftrightarrow_b$ is the union of all branching bisimulations. States $s$ and $t$ are *rooted branching bisimilar*, $s \leftrightarrow_{rb} t$, if for every $\alpha \in A \cup \{\tau\}$, every step $s \xrightarrow{\alpha} s'$ is matched by a single step $t \xrightarrow{\alpha} t'$ with $s' \leftrightarrow_b t'$, and every step $t \xrightarrow{\alpha} t'$ by a single step $s \xrightarrow{\alpha} s'$ with $s' \leftrightarrow_b t'$. Then:

1. $\leftrightarrow_b$ is an equivalence relation and is itself a branching bisimulation; it contains strong bisimilarity and is contained in weak bisimilarity, and both inclusions are strict for suitable transition systems: $\tau.a$ and $a$ are branching but not strongly bisimilar, and $a.(\tau.b + c) + a.b$ and $a.(\tau.b + c)$ are weakly but not branching bisimilar.
2. Over closed terms of $\mathrm{BPA}_\tau$, built from the constants $a \in A \cup \{\tau\}$ with alternative composition $+$ and sequential composition $\cdot$ and interpreted in the source's process-graph model with successful termination, rooted branching bisimilarity is a congruence for $+$ and $\cdot$, and it is the coarsest congruence for these operators contained in $\leftrightarrow_b$.
3. Two closed $\mathrm{BPA}_\tau$ terms are rooted branching bisimilar if and only if their equality is derivable in equational logic from the axioms of $\mathrm{BPA}$, namely $x + y = y + x$, $(x + y) + z = x + (y + z)$, $x + x = x$, $(x + y) \cdot z = x \cdot z + y \cdot z$ and $(x \cdot y) \cdot z = x \cdot (y \cdot z)$, together with the two silent-step laws $x \cdot \tau = x$ and $x \cdot (\tau \cdot (y + z) + y) = x \cdot (y + z)$.

## Expansion

Transitivity of $\leftrightarrow_b$ is the delicate point: the relational composition of two branching bisimulations need not be a branching bisimulation, so the proof goes through the largest branching bisimulation and the stuttering lemma (if $s_0 \xrightarrow{\tau} s_1 \cdots \xrightarrow{\tau} s_n$ with $s_0 \leftrightarrow_b t$ and $s_n \leftrightarrow_b t$, then every $s_i \leftrightarrow_b t$), or through semi-branching bisimulations as in Basten's later proof. The strictness witnesses are checked directly; the second pair is an instance of Milner's law $a.(\tau.x + y) = a.(\tau.x + y) + a.x$, which is sound for observation congruence but not for branching bisimilarity.

The congruence proof builds, from rooted branching bisimilar arguments, a relation on composed graphs and checks the root condition and the branching transfer property for $+$ and $\cdot$; minimality uses summation contexts $(\cdot) + a$ with a suitable visible action $a$. Completeness rewrites closed terms with the BPA axioms to basic terms using prefix-style sequential composition only, then shows that rooted branching bisimilar basic terms reach a common normal form by removing inert $\tau$-steps, those after which all previous options remain available, which corresponds to applications of the two silent-step laws.

Key unstated prerequisites needed before this node is ready for formalization:

- Weak transitions and weak bisimilarity, for the comparison in part 1.
- The stuttering lemma for the largest branching bisimulation, used for transitivity.
- The process-graph model of $\mathrm{BPA}_\tau$ with successful termination, and the operational meaning of $+$ and $\cdot$ on graphs.
- Basic terms and the inert-$\tau$ normal form used in the completeness proof.

## Depends on

- [Strong bisimilarity implies weak bisimilarity](to-hom-weak-bisimilarity.md)
- [Rooted observation congruence](../observational-congruence/rooted-weakly-bisimilar.md)

## Proof depends on

- [Strong bisimilarity implies weak bisimilarity](to-hom-weak-bisimilarity.md)
- [Rooted observation congruence](../observational-congruence/rooted-weakly-bisimilar.md)
- [Complete axiomatization of observation congruence for finite CCS](../process-algebra-laws/observation-congruence-for-finite-ccs.md)

## Sources

- R. J. van Glabbeek and W. P. Weijland, "Branching time and abstraction in bisimulation semantics", Journal of the ACM 43(3) (1996), 555–600, [https://doi.org/10.1145/233551.233556](https://doi.org/10.1145/233551.233556) (definitions of branching and rooted branching bisimulation, the stuttering property, the congruence theorem for $\mathrm{BPA}_\tau$ and the complete axiomatization of closed terms).
- R. J. van Glabbeek and W. P. Weijland, "Branching time and abstraction in bisimulation semantics (extended abstract)", CWI Report CS-R8911 (1989), [https://ir.cwi.nl/pub/5882/5882.pdf](https://ir.cwi.nl/pub/5882/5882.pdf) (Definition 1.5, Lemma 1.3, Theorem 1.4 and Theorem 1.5, where the two silent-step laws appear as H1 and H2).
