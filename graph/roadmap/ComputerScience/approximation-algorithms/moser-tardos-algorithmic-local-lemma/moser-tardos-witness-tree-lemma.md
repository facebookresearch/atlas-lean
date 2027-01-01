# Moser-Tardos witness tree lemma

A *witness tree* is a finite rooted tree whose vertices $v$ carry labels $[v] \in \{1, \dots, m\}$ (standing for the events $A_{[v]}$) such that the label of every child is equal or adjacent to the label of its parent; it is *proper* if distinct children of the same vertex carry distinct labels. To each step $t$ of a valid log of the Moser-Tardos algorithm attach the witness tree $\tau(t)$: start from a root labelled by the event resampled at step $t$, scan the earlier steps backwards, and attach each earlier resampled event that is equal or adjacent to the label of some current vertex as a new child of such a vertex of maximum depth (ties broken arbitrarily), skipping the steps whose event is equal or adjacent to no current label. Every $\tau(t)$ is proper (indeed no two of its vertices at the same depth have equal or adjacent labels), and for every fixed witness tree $\tau$,

$$
\Pr[\tau(t) = \tau \text{ for some step } t] \le \prod_{v \in V(\tau)} \Pr[A_{[v]}].
$$

Moreover, if each $A_i$ satisfies $\Pr[A_i] \le x_i \prod_{j \in \Gamma(i)} (1 - x_j)$ with $x_j \in [0,1)$ and $\Gamma(i)$ containing all events adjacent to $A_i$, then for every root label $i \in \{1, \dots, m\}$ the sum of $\prod_{v \in V(\tau)} \Pr[A_{[v]}]$ over all proper witness trees $\tau$ whose root is labelled $i$ is at most $x_i/(1-x_i)$ (Moser and Tardos, Lemma 2.1 and Section 3).

## Expansion

Statement prerequisites:

- [Moser-Tardos resampling algorithm in the variable model](moser-tardos-algorithm.md)

## Sources

- Robin A. Moser and Gábor Tardos, "A Constructive Proof of the General Lovász Local Lemma", Journal of the ACM 57(2), 2010.
