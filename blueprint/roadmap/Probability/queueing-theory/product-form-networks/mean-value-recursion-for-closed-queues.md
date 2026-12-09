# Mean-value recursion for closed queueing networks

Consider a single-class closed network of $N\ge 1$ single-server FCFS stations with independent exponential service times of rates $\mu_i>0$, as in the [Gordon–Newell product form](stationary-product-form-for-a-closed-queueing-network.md). Fix a strictly positive solution $\lambda$ of the closed traffic equations and, at each population $K$, use the stationary product-form law with weights $\lambda_i/\mu_i$ from that same solution. The resulting ratios $\lambda_j/\lambda_i$ are visit-throughput ratios, not external arrival rates. A service completion ends one visit. A customer routed back to the same station joins the back of that queue for a new visit, which counts toward throughput even though the queue lengths do not change at that instant.

Let $L_i(K)$ be the stationary mean number of customers at station $i$, $X_i(K)$ its stationary visit throughput, and $S_i(K)$ the mean time in the station for a visit sampled at its arrival epochs, including service. Then $L_i(0)=0$, and for $K\ge 1$,

$$
S_i(K)=\frac{L_i(K-1)+1}{\mu_i},\qquad
X_i(K)=\frac{K}{\sum_{j=1}^N (\lambda_j/\lambda_i) S_j(K)},\qquad
L_i(K)=X_i(K)S_i(K).
$$

These relations give the exact stationary means in order of increasing population, starting with $S_i(1)=1/\mu_i$, without evaluating the product-form normalizing constant. Each population step uses $O(N)$ arithmetic operations.

## Depends on

- [Stationary product form for a closed queueing network](stationary-product-form-for-a-closed-queueing-network.md): the network and the stationary law associated with the chosen traffic solution.

## Proof depends on

- [The arrival theorem for closed product-form networks](the-arrival-theorem-for-closed-product-form-networks.md): remove the arriving customer before counting the customers observed at its destination.
- [Little's law](../littles-law/littles-law.md): the sample-path relation underlying the stationwise stationary identity.

## Proof

At population zero every station is empty. At population $K\ge 1$, the arrival theorem gives mean $L_i(K-1)$ other customers at station $i$ when the tagged visit begins. FCFS puts each of these customers ahead of the tagged one. By exponential memorylessness the expected remaining service of a customer already in service is $1/\mu_i$, the same as the mean service time of each customer waiting ahead and of the tagged customer. Conditional on the number observed, the expected duration of the visit is therefore that number plus one, divided by $\mu_i$. Taking expectations gives the first relation.

For the law chosen above, write $G_K$ for the normalizing constant at population $K$. Station $i$ completes visits at rate $\mu_i$ when nonempty. Subtracting one customer at $i$ maps the population-$K$ states in which $i$ is nonempty bijectively to the population-$(K-1)$ states. Their weights differ by the factor $\lambda_i/\mu_i$. Hence

$$
X_i(K)=\mu_i\,\mathbb P(L_i^{\mathrm{state}}>0)
      =\lambda_i\,\frac{G_{K-1}}{G_K},
$$

where $L_i^{\mathrm{state}}$ denotes the queue length under the population-$K$ law. Arrivals and completions have the same stationary visit intensity at each station. In particular, the throughput ratios use the same $\lambda$ as the stationary law.

The stationwise stationary form of Little's law gives $L_i(K)=X_i(K)S_i(K)$. Summing over stations and using the constant total population gives

$$
K=\sum_j L_j(K)=\sum_j X_j(K)S_j(K)
 =X_i(K)\sum_j (\lambda_j/\lambda_i) S_j(K).
$$

The final factor is positive, so division gives the throughput formula. Compute $B(K)=\sum_j\lambda_j S_j(K)$ once for the current population; then $X_i(K)=K\lambda_i/B(K)$ and the station identity update all means in linear time. The zero-population initial values give the stated one-customer initialization.

## Expansion

- State and link the stationary visit form of Little's law for a single station of this closed network, using stationary visit intensity and the mean duration at a visit arrival, including self-routed visits. Relate it to the sample-path identity without assuming a single long-run average represents the chosen stationary law when routing is reducible.
- Record the corresponding whole-network identity as the sum over stations, using the fixed total population and the visit-throughput ratios from the same product-form law.

## Sources

- O. J. Boxma, *Stochastic Performance Modelling*, Eindhoven University of Technology, January 5, 2017, [§7.6, equations (7.11)–(7.12), and §7.8, equations (7.18)–(7.21), pp. 61–63](https://www.win.tue.nl/~iadan/2WB60/lecturenotes.pdf): product form, traffic ratios, the stationary mean relations and the one-customer initialization. The network and traffic solution are paired explicitly here.
- E. D. Lazowska, J. Zahorjan, G. S. Graham and K. C. Sevcik, *Quantitative System Performance: Computer System Analysis Using Queueing Network Models*, Prentice-Hall, 1984, [Chapter 6, §6.4.2, equations (6.1)–(6.3), p. 112, and §6.4.2.1, equation (6.4) and Algorithm 6.2, pp. 114–116](https://homes.cs.washington.edu/~lazowska/qsp/Images/Chap_06.pdf): the exact iteration from zero customers, with one common throughput denominator per population, and its operation count.
