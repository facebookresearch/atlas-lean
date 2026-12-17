# Feasibility of a control improvisation instance

Let $\Sigma$ be a finite alphabet and $\Sigma^*$ its set of finite words, including the empty word. A control improvisation instance is a tuple $(\mathcal I,\alpha,\epsilon,\rho)$, where $\mathcal I$ is a deterministic, nondeterministic, or probabilistic finite automaton on $\Sigma$, $\alpha:\Sigma^*\to\{0,1\}$ is a predicate computed by a Turing machine that halts on every input, and $\epsilon\in[0,1]$ and $\rho\in(0,1]$ are rational. In the deterministic and nondeterministic cases, a word is accepted if it labels a path from the initial state to an accepting state in the finite transition graph; in the deterministic case each state has exactly one outgoing transition for each letter. In the probabilistic case, acceptance means that the probability of ending in an accepting state strictly exceeds a specified cut-point $p\in[0,1)$. Write $I=L(\mathcal I)$ for the accepted language and $A=\{w\in I:\alpha(w)=1\}$ for its admissible subset.

The instance is feasible if there exists a probability mass function $D:\Sigma^*\to[0,1]$ with $\sum_{w\in\Sigma^*}D(w)=1$ such that $D(w)=0$ for $w\notin I$, $D(w)\le\rho$ for every $w\in\Sigma^*$, and $\sum_{w\in A}D(w)\ge 1-\epsilon$.

## Depends on

- [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Daniel J. Fremont, Alexandre Donzé, Sanjit A. Seshia, and David Wessel, Control Improvisation, FSTTCS 2015, LIPIcs 45 (2015), doi:10.4230/LIPIcs.FSTTCS.2015.463; arXiv:1411.0698v5, Section 2.2, Definitions 2.1–2.3.
