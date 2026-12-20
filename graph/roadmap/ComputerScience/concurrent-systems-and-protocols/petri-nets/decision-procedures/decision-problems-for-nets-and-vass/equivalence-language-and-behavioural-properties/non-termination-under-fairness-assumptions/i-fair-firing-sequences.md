# Lookahead fairness of Petri net firing sequences

Fix a marked Petri net and $i\in\mathbb N\cup\{\infty\}$. A transition is
*$i$-enabled* at a marking $M$ if a finite sequence of at most $i$ successive
firings from $M$ leads to a marking enabling it. The sequence may be empty;
for $i=\infty$ there is no bound on its finite length.

Let $M_n$ be the marking after $n$ steps of an infinite firing sequence from
the initial marking. The sequence is *$i$-fair* if each transition $t$ for
which $\{n\in\mathbb N:t\text{ is }i\text{-enabled at }M_n\}$ is infinite
fires infinitely often in the sequence. Fairness without lookahead is the
case $i=0$.

For fixed $i$, *$i$-fair non-termination* asks whether the input net admits
such an infinite $i$-fair sequence.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)
- [Fair firing sequences of Petri nets](fair-firing-sequences.md)

## Proof depends on

None.

## Sources

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, ["A taxonomy of fairness and temporal logic problems for Petri nets"](https://scholars.lib.ntu.edu.tw/bitstreams/52f7e6b0-eafe-4b8e-8c09-f236bd7f4457/download), *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §2, pp. 344–345, and §4, p. 365, definitions before Theorem 4.16.
- Javier Esparza and Mogens Nielsen, ["Decidability issues for Petri nets: a survey"](https://arxiv.org/abs/2411.01592v1), *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994, read as arXiv:2411.01592v1, §2, p. 2, and §3, “Non-termination”, pp. 8–9 (ordinary nets).
