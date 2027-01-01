# Inheritance and mutation in the finite ratchet

Fix an integer $N\ge 1$ and real numbers $0\le s<1$ and $U>0$. Start the
population at any vector $K_0$ of $N$ nonnegative integer mutation loads.
At each generation $t=0,1,\ldots$, draw the parent labels $P_t(i)$ and
new mutation counts $Z_t(i)$ by the finite ratchet's sampling rule at
$K_t$: independent choices with weights $(1-s)^{K_t(j)}$ for parent $j$,
then independent Poisson additions of mean $U$.

The children form the next generation, with loads

$$K_{t+1}(i)=K_t(P_t(i))+Z_t(i),\qquad 1\le i\le N.$$

There is no recombination, back mutation or compensatory mutation. Write
$K_{\min}(t)=\min_{1\le i\le N}K_t(i)$. A **click** at time $t$ means
$K_{\min}(t+1)>K_{\min}(t)$, the loss of the least-loaded class.

## Depends on

- [Random draws for the finite mutation ratchet](ratchet-draws.md)

## Proof depends on

This definition has no proof prerequisites.

## Sources

- J. Audiffren and E. Pardoux, [*Muller's ratchet clicks in finite time*](https://arxiv.org/abs/1303.2037v1), *Stochastic Processes and their Applications* 123 (2013), 2370–2397, §1, pp. 1–2 of arXiv:1303.2037v1: inheritance, clicks and the discrete model before (1.1), with $s=\alpha<1$ and $U=\lambda$.
- A. Etheridge, P. Pfaffelhuber and A. Wakolbinger, [*How often does the ratchet click? Facts, heuristics, asymptotics*](https://arxiv.org/abs/0709.2775v1), in *Trends in Stochastic Analysis* (2009), 365–390, §1, pp. 1–2 of arXiv:0709.2775v1: the minimum load, the meaning of a click and the offspring load as the sum of the parent's count and a Poisson increment.
