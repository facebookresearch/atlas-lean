# Value of a joint policy in a decentralized POMDP

Let a [decentralized POMDP](decentralized-pomdps.md) have $n$ agents, states $S$, joint actions $A$, joint
observations $O$, transition probabilities $T$, observation probabilities $Z(o \mid a, s')$, reward $R$ and
initial state distribution $b_0$, fix a horizon $h \ge 1$, and let $\pi = (\pi_1, \dots, \pi_n)$ be a joint policy
for horizon $h$. The *value* of $\pi$ is the expected total reward over the $h$ stages when every agent follows
its local policy, starting from $s_0 \sim b_0$:

$$
V(\pi) = \mathbb{E}\Big[\sum_{t=0}^{h-1} R(s_t, a_t) \,\Big|\, b_0, \pi\Big].
$$

Fixing $\pi$ turns the process into a Markov chain on pairs $(s_t, \bar o_t)$ of a state and a joint observation
history: from $(s, \bar o)$ it moves to $(s', \bar o\, o)$, each agent's history extended by its own component of
$o$, with probability $Z(o \mid \pi(\bar o), s')\, T(s' \mid s, \pi(\bar o))$. The value is a finite sum over
states and joint observation histories, computed backwards: for joint observation histories $\bar o$ whose
components have length $h - 1$, $V^\pi(s, \bar o) = R(s, \pi(\bar o))$, and for shorter ones

$$
V^\pi(s, \bar o) = R(s, \pi(\bar o)) + \sum_{s' \in S} \sum_{o \in O} Z(o \mid \pi(\bar o), s')\, T(s' \mid s, \pi(\bar o))\, V^\pi(s', \bar o\, o);
$$

then $V(\pi) = \sum_{s \in S} b_0(s)\, V^\pi(s, \bar o_0)$, where $\bar o_0$ is the empty joint observation history.

## Depends on

- [Decentralized POMDPs](decentralized-pomdps.md)

## Sources

- F. A. Oliehoek and C. Amato, *A Concise Introduction to Decentralized POMDPs*, SpringerBriefs in Intelligent Systems, Springer, 2016, doi:[10.1007/978-3-319-28929-8](https://doi.org/10.1007/978-3-319-28929-8). Numbering of the version read, the authors' pre-print at <https://www.fransoliehoek.net/docs/OliehoekAmato16book.pdf> (title page "Author version, July 6, 2015"), which lacks the corrections of the copy-editing phase; the copy at <https://www.ccs.neu.edu/home/camato/publications/OliehoekAmato16book.pdf>, dated April 21, 2016 on its title page, has the same text: Section 3.1, equation (3.1.2) (the expected cumulative reward), and Section 3.4 with Definition 18 (the value $V(\pi)$ of a joint policy), the recursion (3.4.2) with $\Pr(s', o \mid s, a) = \Pr(o \mid a, s') \Pr(s' \mid s, a)$, the remark that fixing the joint policy gives a Markov chain on pairs $(s_t, \bar o_t)$, and equation (3.4.3).
- D. S. Bernstein, R. Givan, N. Immerman and S. Zilberstein, "The complexity of decentralized control of Markov decision processes", *Mathematics of Operations Research* 27(4) (2002) 819–840, doi:[10.1287/moor.27.4.819.297](https://doi.org/10.1287/moor.27.4.819.297). Numbering of the version read, the authors' copy at <http://www.cs.umass.edu/~immerman/pub/bgiz.pdf>: Section 4, the definitions before Theorem 1, which define the value of a joint policy from the initial state as a finite sum over pairs of observation sequences of equal length less than the horizon, for that paper's more general model.
