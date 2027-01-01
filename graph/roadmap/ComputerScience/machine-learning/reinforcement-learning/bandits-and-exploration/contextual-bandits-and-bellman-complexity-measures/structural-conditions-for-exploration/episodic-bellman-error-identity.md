# Finite-horizon value difference as a sum of Bellman errors

Let $M,N$ be two Markov decision processes on the same finite nonempty state and action sets $\mathcal S,\mathcal A$, with positive integer horizon $\tau$ and a common initial distribution $\rho$ on $\mathcal S$. For $D\in\{M,N\}$ and $(s,a)\in\mathcal S\times\mathcal A$, let $P^D(\cdot\mid s,a)$ be the successor distribution and $r^D(s,a)\in[0,1]$ the mean reward. Fix a deterministic policy $\mu:\mathcal S\times\{1,\ldots,\tau\}\to\mathcal A$. For any $v:\mathcal S\to\mathbb R$, define the stage-$i$ Bellman operator of this policy by

$$
(T^D_{\mu,i}v)(s)=r^D(s,\mu(s,i))+\sum_{x\in\mathcal S}P^D(x\mid s,\mu(s,i))v(x).
$$

Let $V^D_{\mu,i}(s)$ be the expectation under $D$ of the sum of the mean rewards $r^D(X_j,\mu(X_j,j))$ for $j=i,\ldots,\tau$ along a trajectory started at $X_i=s$ and following $\mu$. Set $V^D_{\mu,\tau+1}=0$. Forward trajectories in each model use its own successor distributions.

**Lemma.** If $(X_i)_{i=1}^{\tau+1}$ follows $\mu$ in $N$ with $X_1\sim\rho$, then

$$
\sum_{s\in\mathcal S}\rho(s)\bigl(V^M_{\mu,1}(s)-V^N_{\mu,1}(s)\bigr)=\mathbb E_{N,\mu,\rho}\left[\sum_{i=1}^{\tau}\bigl((T^M_{\mu,i}-T^N_{\mu,i})V^M_{\mu,i+1}\bigr)(X_i)\right].
$$

## Proof

One-step conditioning gives $V^D_{\mu,i}=T^D_{\mu,i}V^D_{\mu,i+1}$. Write $d_i=V^M_{\mu,i}-V^N_{\mu,i}$. Subtract the two recursions, adding and subtracting $T^N_{\mu,i}V^M_{\mu,i+1}$. At $X_i$, the result is the displayed one-step Bellman error plus $\mathbb E_{N,\mu,\rho}[d_{i+1}(X_{i+1})\mid X_i]$. Take expectations and sum over $i=1,\ldots,\tau$; the differences telescope because $d_{\tau+1}=0$.

## Proof depends on

- One-step conditioning for a Markov process and the tower property of conditional expectation.

## Sources

- I. Osband, D. Russo, and B. Van Roy, *(More) Efficient Reinforcement Learning via Posterior Sampling*, NeurIPS 2013, arXiv:1306.0940v5, §2 (value function, p. 3), Lemma 2 and equation (5) (§5, p. 5), and equation (6) (§5.1, p. 6). <https://arxiv.org/pdf/1306.0940v5>
