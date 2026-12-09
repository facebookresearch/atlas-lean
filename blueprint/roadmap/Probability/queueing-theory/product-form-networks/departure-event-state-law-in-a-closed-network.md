# Departure-epoch state law in a closed network

Consider a closed network with a fixed positive population and single-server exponential stations in a stationary regime. Write $X(t)$ for its queue-length vector and $\pi$ for its time-stationary law. At station $i$, service has rate $\mu_i>0$ when it is occupied, and completing customers are independently routed according to the probabilities $p_{ij}$.

Select the moves from station $i$ to any other station, or only the moves from $i$ to a particular station $j\ne i$. Set $c_i=1-p_{ii}$ in the first case and $c_i=p_{ij}$ in the second. In state $n$ the selected-event rate is $r_i(n)=\mu_i c_i\mathbf{1}_{\{n_i>0\}}$. If the stationary intensity $\eta_i=\sum_n\pi(n)r_i(n)$ is positive, the state just before a typical selected move has the Palm law

$$
\mathbb P_i^0(X(0-)=n)=\frac{\pi(n)r_i(n)}{\eta_i}.
$$

Typical moves are sampled by event intensity, not by the ordinary stationary clock. A service completion routed back to the same station does not change the queue-length vector and is not a selected move here.

## Depends on

- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md): the queue-length chain and its transition rates.

## Proof

For a selected transition from $n$ to $n-e_i+e_j$, the stationary intensity is the mass $\pi(n)$ times its transition rate $\mu_i p_{ij}$ if $n_i>0$. This is the selected-transition intensity formula of Theorem 7.12(2)–(4). Sum over the selected destinations to obtain $\pi(n)r_i(n)$ and divide by the total selected intensity $\eta_i$.

## Expansion

Specify the stationary process of selected jumps of the queue-length chain and the law sampled at those jumps. State and link the selected-transition intensity formula for that process.

## Sources

- J.-Y. Le Boudec, *Performance Evaluation of Computer and Communication Systems*, author's version 2.3.2, July 26, 2026, <https://leboudec.github.io/perfeval/book/perf.pdf>, §7.2.2, equation (7.22), and §7.5.1, pp. 227–228, Theorem 7.12(2)–(4) for selected state-changing transitions.
- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology lecture notes, January 5, 2017, <https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf>, §§7.2 and 7.6 for the service and routing model.
