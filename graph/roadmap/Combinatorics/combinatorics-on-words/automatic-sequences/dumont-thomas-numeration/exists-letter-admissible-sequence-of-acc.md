# Accepted digit words come from admissible sequences

Let $\eta : A \to A^*$ be any morphism on an alphabet $A$ (possibly erasing), let $x \in A$, let $k \ge 1$, and let $v_0, v_1, \dots, v_{k-1}$ be natural
numbers. If the digit word $v_{k-1} v_{k-2} \cdots v_0$ is accepted by the automaton
$\mathcal{A}_{\eta,x}$ (that is, its run from $x$ is defined), then there is an $x$-admissible
sequence $(m_i, a_i)_{0 \le i \le k-1}$ with $|m_i| = v_i$ for every $i < k$.

## Sources

- Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.8.

The source assumes $\eta$ is a substitution (nonerasing, with a growing letter); the general morphism case is derived here.
