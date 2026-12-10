# Relative inductiveness and inductive clause generalization in IC3

In IC3 (property-directed reachability), strengthening frames by any clause inductive relative to a frame preserves all global frame invariants, and dropping literals from a blocking clause while preserving relative inductiveness yields a stronger sound lemma that blocks an entire cube of bad-state predecessors.

Let $(I, T)$ be a finite transition system with safe state set $P$, and let $F_0, F_1, \dots, F_k$ ($k \ge 1$) be a sequence of state sets satisfying the [IC3 frame invariants](../../safety-verification/frame-invariants-of-ic3.md): $F_0 = I$, $F_i \subseteq F_{i+1}$ for $0 \le i < k$, $F_i \subseteq P$ for $0 \le i < k$, and $\mathrm{Img}_T(F_i) \subseteq F_{i+1}$ for $0 \le i < k$.

A state predicate (clause) $c$ is *inductive relative to $F_i$* ($0 \le i < k$) if

$$
I \subseteq c \qquad \text{and} \qquad \mathrm{Img}_T(F_i \cap c) \subseteq c.
$$

**Theorem.** For every index $i$ with $0 \le i < k$:

1. **Frame strengthening.** If $c$ is inductive relative to $F_i$, then replacing $F_j$ by $F_j \cap c$ for every $j \in \{0, 1, \dots, i + 1\}$ preserves all four IC3 frame invariants. (Because $I \subseteq c$, $F_0 = I$ is unchanged; monotonicity $F_j \cap c \subseteq F_{j+1} \cap c$ holds for $j \le i$, and $F_{i+1} \cap c \subseteq F_{i+1} \subseteq F_{i+2}$ if $i + 1 < k$; and for every $j \le i$, $\mathrm{Img}_T(F_j \cap c) \subseteq \mathrm{Img}_T(F_i \cap c) \subseteq c$ as well as $\mathrm{Img}_T(F_j \cap c) \subseteq \mathrm{Img}_T(F_j) \subseteq F_{j+1}$.)
2. **Inductive generalization.** Given a state cube $s$ with $I \cap s = \emptyset$ (typically a bad-state predecessor whose negation $\neg s$ was first shown inductive relative to $F_i$), any subclause $d$ of $\neg s$ (obtained by dropping literals, so $d \subseteq \neg s$ as state sets) that still satisfies $I \subseteq d$ and $\mathrm{Img}_T(F_i \cap d) \subseteq d$ is inductive relative to $F_i$, preserves all frame invariants when conjoined to $F_0, \dots, F_{i+1}$, and excludes every state in the generalized cube $\neg d \supseteq s$.
3. **Forward clause propagation.** If $c$ holds in $F_i$ ($F_i \subseteq c$) and $\mathrm{Img}_T(F_i) \subseteq c$, then replacing $F_{i+1}$ by $F_{i+1} \cap c$ preserves all IC3 frame invariants.

## Depends on

- [Frame invariants of IC3](../../safety-verification/frame-invariants-of-ic3.md)
- [Safety by inductive invariants](../../safety-verification/safety-by-inductive-invariants.md)

## Proof depends on

- [Frame invariants of IC3](../../safety-verification/frame-invariants-of-ic3.md)
- [IC3 decides safety of finite transition systems](../../safety-verification/ic3-decides-safety-of-finite-transition-systems.md)

## Sources

- A. R. Bradley, "SAT-based model checking without unrolling", *VMCAI 2011*, LNCS 6538, Springer, 2011, pp. 70–87, Section 3, <https://doi.org/10.1007/978-3-642-18275-4_7>
- N. Een, A. Mishchenko, and R. Brayton, "Efficient implementation of property directed reachability", *Proceedings of Formal Methods in Computer-Aided Design (FMCAD 2011)*, 2011, pp. 125–134, Section II
