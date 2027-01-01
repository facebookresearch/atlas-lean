# Simulating a VASS by an ordinary Petri net with one final marking

Let $k\ge 1$ and let $A$ be a $k$-dimensional vector addition system with states (VASS) over a finite alphabet $\Sigma$. Each transition $(q,a,e,q')$ reads one letter $a\in\Sigma$ and takes $(q,v)$ to $(q',v+e)$, where $q,q'$ are control states and $v\in\mathbb N^k$. Its effect $e\in\mathbb Z^k$ is allowed exactly when $v+e\in\mathbb N^k$. The counters start at zero in the initial state. Write $L_0(A)$ for the language of runs ending in any designated final state with **all counters zero**. No determinism assumption is made.

**Theorem (derived here).** Given the finite tables of $A$ and a letter $b\in\Sigma$, one can effectively construct an ordinary Petri net $N$ with initial marking $M_0$, a labeling $\ell$ assigning one letter of $\Sigma$ to each transition, and one final marking $M^f$, such that

$$
\{\ell(\sigma) : M_0 \xrightarrow{\sigma} M^f\} = \{wb : w\in L_0(A)\}.
$$

Here $\sigma$ ranges over finite firing sequences, $\ell(\sigma)$ concatenates their labels, and all arcs have weight one. There is a set of at most $k$ places outside which every reachable marking has at most one token per place. The net language is regular if and only if $L_0(A)$ is regular. The letter $b$ may occur also in $w$; the empty input to $A$ corresponds to the one-letter word $b$.

## Depends on

- [Vector addition systems with states and reachability acceptance](../../../../../../../TheoryOfComputation/undecidable-problems/counter-and-vector-addition-systems/history-deterministic-vector-addition-systems/history-deterministic-vector-addition-systems.md)
- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Reachability set and reachability graph](../../../../reachability-set-and-reachability-graph.md)
- [Regular languages](../../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- [Kleene's theorem](../../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Single-letter languages are regex-denoted](../../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/char.md)
- [Regex-denoted languages are closed under concatenation](../../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/mul.md)
- [Regular languages are closed under right quotients by arbitrary languages](../../../../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/closure-properties-and-constructions/closure-properties-of-regular-languages/right-quotient-set.md)

## Expansion

Separate the effective encoding of arbitrary integer effects by unit arcs from the single-final-marking construction. The first step must match runs in both directions without silent transitions and keep all auxiliary places safe. The second must handle several or no final states and distinguish an exact zero vector from a positive counter value at a final state.

## Sources

The simulation and regularity equivalence are derived here. The sources supply the two models:

- Sougata Bose, David Purser and Patrick Totzke, [*History-Deterministic Vector Addition Systems*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol279-concur2023/LIPIcs.CONCUR.2023.18/LIPIcs.CONCUR.2023.18.pdf), CONCUR 2023, LIPIcs 279, article 18, §2, pp. 18:3–18:4 (VASS without silent transitions and the reachability acceptance convention).
- Javier Esparza and Mogens Nielsen, [*Decidability Issues for Petri Nets – a survey*](https://arxiv.org/abs/2411.01592v1), *Journal of Information Processing and Cybernetics* 30(3), 1994, pp. 143–160, read as arXiv:2411.01592v1, §2, PDF pp. 2–3 (unit arcs, firing, labeling and language relative to a final marking).
