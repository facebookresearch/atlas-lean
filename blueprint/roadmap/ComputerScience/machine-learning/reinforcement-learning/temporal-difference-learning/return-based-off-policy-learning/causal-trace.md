# Causal trace

Let $X$ and $A$ be sets of states and actions, not necessarily finite or nonempty. For $s \ge 1$ let $H_s$ be the set of histories $h_s = (x_0, a_0, \dots, x_{s-1}, a_{s-1}, x_s)$ of length $s$, with any states $x_j \in X$ and actions $a_j \in A$; a history ends with a state and does not contain the action taken there. A *causal trace* is a sequence $c = (c_s)_{s \ge 1}$ of functions

$$c_s : A \times H_s \to [0, \infty) ;$$

there is no coefficient $c_0$.

## Remarks

The source's claims beyond the statement above. Munos, Stepleton, Harutyunyan and Bellemare, Section 1 (p. 2): "We consider an agent interacting with a Markov Decision Process $(\mathcal X, \mathcal A, \gamma, P, r)$. $\mathcal X$ is a finite state space, $\mathcal A$ the action space" and "For notational simplicity we will consider a finite action space, but the case of infinite – possibly continuous – action space can be handled by the Retrace($\lambda$) algorithm as well." The source states this without proof. Section 2 (p. 3), of its operator (3): "for some non-negative coefficients $(c_s)$" and "we informally call the coefficients $(c_s)$ the traces of the operator."; its products, with "$(\prod_{s=1}^t c_s) = 1$ when $t = 0$", are on [Product of a causal trace along a trajectory](trace-prod.md). Section 3.1 (p. 4), for [admissible causal traces](is-admissible.md): "Our first result states the $\gamma$-contraction of the operator (3) defined by any set of non-negative coefficients $c_s = c_s(a_s, \mathcal F_s)$ (in order to emphasize that $c_s$ can be a function of the whole history $\mathcal F_s$) under the assumption that $0 \le c_s \le \frac{\pi(a_s|x_s)}{\mu(a_s|x_s)}$." See [Admissibility as a bound by the ratio of the policies](../is-admissible-iff.md), [A history-dependent policy never takes an action of probability zero](../law-apply-eq-zero-of-action-law-eq-zero.md) and [The values of a trace at actions of behaviour probability zero do not matter](../sum-law-mul-trace-prod-congr.md). Section 3.2 (p. 5): its Markovian traces are on [Markovian causal trace](is-markovian.md).

## Sources

- R. Munos, T. Stepleton, A. Harutyunyan and M. G. Bellemare, *Safe and Efficient Off-Policy Reinforcement Learning*, Advances in Neural Information Processing Systems 29 (NIPS 2016), arXiv:1606.02647v2, <https://arxiv.org/abs/1606.02647v2>: Section 1 (the setting and the history $\mathcal{F}_t$, p. 2), Section 2 (the traces $(c_s)$ and the empty product, p. 3), Section 3.1 (history-dependent traces and the bound $c_s \le \pi/\mu$, p. 4), Section 3.2 (Markovian traces, p. 5).
