# Value of a joint policy in a decentralized POMDP

Let a [decentralized POMDP](decentralized-pomdps.md) have $n$ agents, states $S$, joint actions $A$, joint
observations $O$, transition probabilities $T$, observation probabilities $Z(o \mid a, s')$, reward $R$ and
initial state distribution $b_0$, fix a horizon $h \ge 1$, and let $\pi = (\pi_1, \dots, \pi_n)$ be a joint policy
for horizon $h$. The *value* of $\pi$ is the expected total reward over the $h$ stages when every agent follows
its local policy, starting from $s_0 \sim b_0$:

$$
V(\pi) = \mathbb{E}\Big[\sum_{t=0}^{h-1} R(s_t, a_t) \,\Big|\, b_0, \pi\Big].
$$

## Depends on

- [Decentralized POMDPs](decentralized-pomdps.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. "For the last stage $t = h - 1$, the value is given simply by the immediate reward $V^\pi(s_{h-1}, \bar o_{h-1}) = R(s_{h-1}, \pi(\bar o_{h-1}))$. For all other stages, the expected value is given by: $V^\pi(s_t, \bar o_t) = R(s_t, \pi(\bar o_t)) + \sum_{s_{t+1} \in S} \sum_{o_{t+1} \in O} \Pr(s_{t+1}, o_{t+1} \mid s_t, \pi(\bar o_t))\, V^\pi(s_{t+1}, \bar o_{t+1})$. Here, the probability is simply the product of the transition and observation probabilities $\Pr(s', o \mid s, a) = \Pr(o \mid a, s') \cdot \Pr(s' \mid s, a)$. In essence, fixing the joint policy transforms the Dec-POMDP to a Markov chain with states $(s_t, \bar o_t)$." (Section 3.4, equation (3.4.2) and the text after it, p. 38.) "The value $V(\pi)$ is then given by weighting these pairs according to the initial state distribution $b_0$: $V(\pi) = \sum_{s_0 \in S} b_0(s_0)\, V^\pi(s_0, \bar o_0)$." (Section 3.4, equation (3.4.3), p. 38.)

## Sources

- F. A. Oliehoek and C. Amato, *A Concise Introduction to Decentralized POMDPs*, SpringerBriefs in Intelligent Systems, Springer, 2016, doi:[10.1007/978-3-319-28929-8](https://doi.org/10.1007/978-3-319-28929-8). Numbering of the version read, the authors' pre-print at <https://www.fransoliehoek.net/docs/OliehoekAmato16book.pdf> (title page "Author version, July 6, 2015"), which lacks the corrections of the copy-editing phase; the copy at <https://www.ccs.neu.edu/home/camato/publications/OliehoekAmato16book.pdf>, dated April 21, 2016 on its title page, has the same text: Section 3.1, equation (3.1.2) (the expected cumulative reward), and Section 3.4 with Definition 18 (the value $V(\pi)$ of a joint policy), the recursion (3.4.2) with $\Pr(s', o \mid s, a) = \Pr(o \mid a, s') \Pr(s' \mid s, a)$, the remark that fixing the joint policy gives a Markov chain on pairs $(s_t, \bar o_t)$, and equation (3.4.3).
- D. S. Bernstein, R. Givan, N. Immerman and S. Zilberstein, "The complexity of decentralized control of Markov decision processes", *Mathematics of Operations Research* 27(4) (2002) 819–840, doi:[10.1287/moor.27.4.819.297](https://doi.org/10.1287/moor.27.4.819.297). Numbering of the version read, the authors' copy at <http://www.cs.umass.edu/~immerman/pub/bgiz.pdf>: Section 4, the definitions before Theorem 1, which define the value of a joint policy from the initial state as a finite sum over pairs of observation sequences of equal length less than the horizon.
