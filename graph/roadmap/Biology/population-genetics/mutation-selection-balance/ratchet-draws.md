# Random draws for the finite mutation ratchet

Let $N\ge 1$ be an integer and let $0\le s<1$ and $U>0$ be real. In a
generation with nonnegative integer loads $k=(k_1,\ldots,k_N)$, the $N$
children draw parent labels $P_i$ and new mutation counts $Z_i$. Given the
history through the current generation, all $2N$ draws are independent, with

$$\mathbb P(P_i=j\mid\text{history})=p_s(k,j),\qquad
\mathbb P(Z_i=m\mid\text{history})=e^{-U}\frac{U^m}{m!}.$$

Here $i,j\in\{1,\ldots,N\}$, $m\in\{0,1,\ldots\}$, and $p_s(k,j)$ is
the weight $(1-s)^{k_j}$ divided by the sum of the weights of all parents.
The mutation draws are fresh in every generation and do not depend on the
current loads.

## Depends on

- [Parent choice in the finite mutation ratchet](ratchet-parent.md)
- [Poisson probability](../../../Probability/central-limit-theorems/chen-stein-poisson-approximation/poisson-prob.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- J. Audiffren and E. Pardoux, [*Muller's ratchet clicks in finite time*](https://arxiv.org/abs/1303.2037v1), *Stochastic Processes and their Applications* 123 (2013), 2370–2397, §1, p. 2 of arXiv:1303.2037v1: the discrete sampling rule, including $\alpha=0$, with $s=\alpha$ and $U=\lambda$; here $s<1$.
- A. Etheridge, P. Pfaffelhuber and A. Wakolbinger, [*How often does the ratchet click? Facts, heuristics, asymptotics*](https://arxiv.org/abs/0709.2775v1), in *Trends in Stochastic Analysis* (2009), 365–390, §1, p. 2 and §2, pp. 3–5, (2.1) of arXiv:0709.2775v1: independent parent choices and independent Poisson additions in the Wright–Fisher model. Section 2 takes $0<s<1$.
