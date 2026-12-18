# Inference of finite automata without reset via homing sequences

Rivest and Schapire showed that an unknown strongly connected finite automaton with observable outputs can be learned without a reset from experiments and equivalence queries, using homing sequences to orient the learner.

**Theorem (Rivest–Schapire, 1993).** Let $M$ be an unknown deterministic finite automaton with input alphabet $\Sigma$, a finite output alphabet observed at every state, and $n$ states, and assume that $M$ is strongly connected and reduced (distinct states are distinguishable by output sequences). The learner can apply an input symbol, after which $M$ moves to the next state and the learner observes the new output; there is no reset. The learner may also ask an equivalence query with a hypothesis automaton $\hat M$ together with a designated hypothesis state $\hat q$; the answer is either "yes", meaning $\hat M$ started in $\hat q$ produces the same output sequences as $M$ from its current state, or a counterexample input word $w$ of length at most $L$ that is then executed on $M$. There is a deterministic algorithm that, given $\Sigma$ and $n$, outputs an automaton $\hat M$ and a state $\hat q$ such that $(\hat M, \hat q)$ is output-equivalent to $M$ from its current state, using a number of steps polynomial in $n$, $|\Sigma|$ and $L$.

## Expansion

A homing sequence $h$ is an input word such that the output sequence produced while executing $h$ determines the state reached at its end. Every reduced automaton with $n$ states has a homing sequence of length $O(n^2)$, but the learner does not know one. Rivest and Schapire run independent copies of Angluin's $L^*$ algorithm, one for each output sequence observed after executing the current candidate homing sequence; each copy treats the state reached as its start state. If a candidate $h$ is not actually homing, two copies obtain inconsistent observations, which yields an extension of $h$; at most $n$ extensions are needed. Strong connectivity lets the learner return to states without a reset. Equivalence queries are posed relative to the current state, so the algorithm identifies $M$ only up to output equivalence from the state reached, not an inaccessible historical start state.

Key unstated prerequisites needed before this node is ready for formalization:

- Homing sequences of reduced automata and their construction by refinement.
- Angluin's $L^*$ algorithm and observation tables.
- The learning model without reset and equivalence queries relative to the current state.

## Depends on

- [Minimally adequate teacher and observation tables](minimally-adequate-teacher-and-observation-tables.md)

## Proof depends on

- [Minimally adequate teacher and observation tables](minimally-adequate-teacher-and-observation-tables.md)
- [L* termination, correctness and query bound](l-termination-correctness-and-query-bound.md)

## Sources

- R. L. Rivest and R. E. Schapire, "Inference of finite automata using homing sequences", Information and Computation 103(2) (1993), 299–347, [doi:10.1006/inco.1993.1021](https://doi.org/10.1006/inco.1993.1021) (main theorem on learning without reset).
