# Stationary product form for a closed queueing network

Consider a closed network of $N\ge 1$ single-server first-come, first-served stations with a fixed population $K\ge 1$ and no external arrivals or departures. At station $i$ the service times are exponential with rate $\mu_i>0$ and independent of one another and of the routing decisions. On completing service at $i$ a customer goes to station $j$ with probability $p_{ij}$, independently of the past given $i$, where $P=(p_{ij})$ is row-stochastic.

The queue-length vector is a continuous-time Markov chain on

$$
S_K=\{n\in\mathbb{Z}_{\ge 0}^N:\textstyle\sum_{i=1}^N n_i=K\}.
$$

Writing $e_i$ for the $i$th coordinate vector, the generator $Q$ has rate $\mu_i p_{ij}$ from $n$ to $n-e_i+e_j$ when $i\ne j$ and $n_i\ge 1$. All other off-diagonal rates vanish; a return to the same station does not change $n$. Diagonal entries are the negatives of the sums of the off-diagonal entries in their rows.

Given any strictly positive solution $\Lambda$ of the closed traffic equations $\Lambda P=\Lambda$, a stationary distribution in Gordon–Newell product form on $S_K$ is

$$
\pi(n)=\frac{1}{G(N,K)}\prod_{i=1}^N(\Lambda_i/\mu_i)^{n_i},\qquad
G(N,K)=\sum_{m\in S_K}\prod_{i=1}^N(\Lambda_i/\mu_i)^{m_i}.
$$

It satisfies the global balance equations $\pi Q=0$, so $\pi e^{tQ}=\pi$ for every $t\ge 0$. Detailed balance need not hold. The product of weights on the fixed-total state space is not a product of marginal laws when $N\ge 2$.

## Depends on

- [Routing balance in a closed queueing network](routing-balance-in-a-closed-queueing-network.md)
- [Transition semigroup of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Detailed balance](../../markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)

## Proof depends on

- [Invariance under the semigroup](../../markov-chains/finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/vec-mul-eq-zero-iff-forall-vec-mul-ctmc.md): a probability row vector satisfying $\pi Q=0$ stays fixed under the transition semigroup.

## Proof

For a fixed $n\in S_K$ and a station $i$ with $n_i\ge 1$, the states that can enter $n$ by moving a customer to $i$ are $n-e_i+e_j$ with $j\ne i$, with rates $\mu_j p_{ji}$. Their total incoming probability flux is

$$
\sum_{j\ne i}\pi(n-e_i+e_j)\mu_jp_{ji}
=\pi(n)\frac{\mu_i}{\Lambda_i}\sum_{j\ne i}\Lambda_jp_{ji}
=\pi(n)\mu_i(1-p_{ii}).
$$

This is also the flux out of $n$ from service at $i$, by the row sum of $P$. Summing over occupied $i$ gives global balance. The weights are strictly positive on the nonempty finite set $S_K$, so division by their sum gives a probability distribution. This balance calculation takes the positive solution as input; it does not require irreducibility of $P$ or claim uniqueness of the stationary law.

For example, take $K=1$ and the one-direction cyclic routing of Boxma's Remark 7.10 with $N\ge 3$. The forward flux from $e_i$ to the state with the customer at the next station is positive, and the reverse flux is zero. This is the nonreversible one-customer case treated by Kiessler. For $N\ge 2$ the two events $n_1=K$ and $n_2=K$ have positive probabilities and cannot occur together, since the total is the fixed positive number $K$.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, lecture notes, Eindhoven University of Technology, January 5, 2017, [§7.2 and §7.6, equations (7.11)–(7.12) and Remarks 7.10–7.11](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf), for the single-server model, normalized product form, one-direction cyclic routing and dependence of the queue lengths.
- L. Breuer and D. Baum, *An Introduction to Queueing Theory and Matrix-Analytic Methods*, Springer (2005), [Chapter 5, §1, equations (5.2) and (5.4), and §2, pp. 83–85, equations (5.13)–(5.14)](https://doi.org/10.1007/1-4020-3631-0_5), for global versus detailed balance and the proof by closing the network (zero external arrival and exit rates).
- H. Daduna, *Stochastic Networks with Product Form Equilibrium*, *Handbook of Statistics* 19 (2001), [Definition 2.9, Theorem 2.10 and Remark 2.11, pp. 315–317](https://doi.org/10.1016/S0169-7161(01)19013-9), for the queue-length generator and dependence in the irreducible model.
- P. C. Kiessler, *Reversibility and Flows in Queueing Networks*, doctoral dissertation, Virginia Tech (1983), [Chapter V, §5.3, Theorem 3.2, and §5.4, pp. 89–92](https://vtechworks.lib.vt.edu/items/8782c4cf-9d74-4a96-b4a9-89c6636e868f), for the nonreversible one-customer closed network and the link between routing and queue-length reversibility.
- W. J. Gordon and G. F. Newell, [“Closed Queuing Systems with Exponential Servers”](https://doi.org/10.1287/opre.15.2.254), *Operations Research* 15 (1967), pp. 254–265, for the original model and equilibrium-equation method described in the abstract.
