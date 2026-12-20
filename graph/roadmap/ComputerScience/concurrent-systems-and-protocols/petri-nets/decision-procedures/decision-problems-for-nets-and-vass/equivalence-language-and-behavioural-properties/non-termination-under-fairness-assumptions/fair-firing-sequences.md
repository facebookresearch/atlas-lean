# Fair firing sequences of Petri nets

Let $P$ and $T$ be the finite sets of places and transitions of a marked Petri net.
Write $w(p,t)$ and $w(t,p)$ for the input and output weights at $p\in P$ of
$t\in T$, with zero for a missing arc. In an ordinary net every present arc
has weight one. A marking $M:P\to\mathbb N$ enables $t$
if $M(p)\ge w(p,t)$ for all $p$. Firing an enabled $t$ gives the marking
$M'(p)=M(p)-w(p,t)+w(t,p)$.

In an infinite firing sequence $t_0,t_1,\ldots$ from the initial marking $M_0$,
each $t_n$ is enabled at $M_n$ and its firing gives $M_{n+1}$. The sequence is
*fair* if, for each $t\in T$, infinitely many indices $n$ with $t$ enabled at
$M_n$ imply infinitely many indices $m$ with $t_m=t$.

For a family $\mathcal F$ of subsets of $T$, *fairness with respect to*
$\mathcal F$ requires the following for each $A\in\mathcal F$: if some member
of $A$ is enabled at infinitely many positions, some member of $A$, not
necessarily the same one, fires infinitely often.

The non-termination problem for either condition asks whether the given net
admits an infinite firing sequence satisfying it. In the family version the
input also specifies $\mathcal F$.

## Depends on

- [Place/transition Petri nets](../../../../place-transition-petri-nets.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, ["Decidability issues for Petri nets: a survey"](https://arxiv.org/abs/2411.01592v1), *Journal of Information Processing and Cybernetics (EIK)* 30(3):143–160, 1994, read as arXiv:2411.01592v1, §2, p. 2, and §3, “Non-termination”, p. 8 (ordinary nets).

- Rodney R. Howell, Louis E. Rosier and Hsu-Chun Yen, ["A taxonomy of fairness and temporal logic problems for Petri nets"](https://scholars.lib.ntu.edu.tw/bitstreams/52f7e6b0-eafe-4b8e-8c09-f236bd7f4457/download), *Theoretical Computer Science* 82(2):341–372, 1991, National Taiwan University copy, §2, pp. 344–345, and §4, pp. 357–358 (fairness and fairness with respect to a family).
