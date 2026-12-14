# Transition systems for operational semantics

A *terminal transition system* $\langle \Gamma, \to, T \rangle$ consists of a set $\Gamma$ of *configurations*, a *transition relation* $\to \subseteq \Gamma \times \Gamma$, and a set $T \subseteq \Gamma$ of *terminal* configurations from which there is no transition: if $\gamma \in T$, then $\gamma \to \gamma'$ holds for no $\gamma'$. The transition relation need not be deterministic.

## Related topics

- [Behaviour of a terminal transition system](behaviour-of-a-terminal-transition-system.md)

## Sources

- G. D. Plotkin, "A structural approach to operational semantics", *Journal of Logic and Algebraic Programming* 60–61:17–139, 2004, <https://homepages.inf.ed.ac.uk/gdp/publications/sos_jlap.pdf>, Section 1.2: Definition 1 (transition systems) and Definition 2 (terminal transition systems, with no transitions from terminal configurations).
