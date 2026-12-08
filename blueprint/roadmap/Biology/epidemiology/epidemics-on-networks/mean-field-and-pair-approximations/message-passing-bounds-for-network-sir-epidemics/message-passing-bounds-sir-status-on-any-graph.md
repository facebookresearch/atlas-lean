# Message passing bounds SIR status on any graph

This page compares the message-passing approximation with the true stochastic SIR epidemic on a general graph, where contact and recovery times of each individual may be correlated. It asks how the approximate probabilities of being susceptible or recovered at a fixed time relate to the true ones.

Let $G = (V, E)$ be a locally finite graph (finite or countable) with neighbourhoods $N_i$. Each individual $i$ is initially infected, susceptible or recovered/vaccinated with probabilities $1 - y_i - z_i$, $z_i$, $y_i$. If infected, $i$ has infectious period $\mu_i$ and makes contact with neighbour $j$ at time $\omega_{ji}$ after its infection, and the contact is infectious if $\omega_{ji} < \mu_i$. Assume:
- for each $i$ the family $\{-\mu_i\} \cup \{\omega_{ji} : j \in N_i\}$ is **associated**, i.e. $E[f g] \ge E[f]\,E[g]$ for all non-decreasing $f, g$ of these variables (independence is a special case);
- the individual vectors $X_i$, each formed by $i$'s initial state, $\mu_i$ and the $\omega_{ji}$ ($j \in N_i$), are mutually independent over $i$, so in particular the initial states of different individuals are mutually independent;
- for each $i$, the initial state of $i$ is independent of the family $\{-\mu_i\} \cup \{\omega_{ji} : j \in N_i\}$.

Let $f_{ij}(\tau)$ be the density of the time, measured from $j$'s infection, at which $j$ makes an infectious contact to $i$, that is $f_{ij}(\tau) = h_{ij}(\tau)\,P(\mu_j > \tau \mid \omega_{ij} = \tau)$, where $h_{ij}$ is the density of $\omega_{ij}$. Let $r_i$ be the density of $\mu_i$. The **message-passing system** is

$$F_{i\leftarrow j}(t) = 1 - \int_0^t f_{ij}(\tau)\Bigl(1 - y_j - z_j \prod_{k \in N_j\setminus i} F_{j\leftarrow k}(t - \tau)\Bigr)d\tau,$$

$$S^{(i)}_{\mathrm{mes}}(t) = z_i \prod_{j \in N_i} F_{i\leftarrow j}(t), \qquad R^{(i)}_{\mathrm{mes}}(t) = y_i + \int_0^t r_i(\tau)\bigl[1 - y_i - S^{(i)}_{\mathrm{mes}}(t - \tau)\bigr]d\tau,$$

where $F_{i\leftarrow j}(t)$ approximates the probability that $i$, held in the cavity state (unable to transmit), has received no infectious contact from $j$ by time $t$. $P(i \text{ susceptible at } t)$ and $P(i \text{ recovered at } t)$ are the probabilities, in the stochastic epidemic, that $i$ is susceptible, respectively recovered or vaccinated, at time $t$. The expected epidemic size at time $t$ is the expected number of individuals infected during $(0, t]$, that is $\sum_i z_i - \sum_i P(i \text{ susceptible at } t)$.

**Theorem.** For all $t \ge 0$ and $i \in V$, $P(i \text{ susceptible at } t) \ge S^{(i)}_{\mathrm{mes}}(t)$ and $P(i \text{ recovered at } t) \le R^{(i)}_{\mathrm{mes}}(t)$, with equality when $G$ is a tree or forest. Summing over $i$, message passing gives an upper bound on the expected epidemic size at every time.

## Expansion

In the true process the event that $i$ escapes infection from $j$ depends on whether $j$ escapes from its other neighbours, and these escape events are positively correlated through shared ancestors on cycles. Association of each individual's contact and recovery times and the Harris–FKG inequality give $P(\cap_j \text{no infection from } j) \ge \prod_j P(\text{no infection from } j)$, which is the direction of the theorem. On a tree the cavity events are independent and the inequality is an equality.

## Sources

- R. R. Wilkinson, F. G. Ball, K. J. Sharkey, "The relationships between message passing, pairwise, Kermack–McKendrick and stochastic SIR epidemic models", Journal of Mathematical Biology (2017), Section 2.2, Theorem 2 and Corollary 1, <https://doi.org/10.1007/s00285-017-1123-8>, PMCID PMC5641366.
