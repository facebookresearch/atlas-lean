# Interface Rate Factorization for TIS and Forward Flux Sampling

For nested interfaces of an order parameter, the rate constant equals the flux of exits from the reactant set times the product of conditional probabilities of reaching each next interface before returning, an exact identity that transition interface sampling and forward flux sampling estimate.

Let $(X_k)_{k\ge0}$ be a stationary, positive Harris recurrent Markov chain on a measurable space $E$ (for example a time-discretized trajectory), and let $\lambda:E\to\mathbb R$ be measurable. Fix interfaces $\lambda_0<\lambda_1<\dots<\lambda_n$, $n\ge1$, and set $A=\lbrace\lambda<\lambda_0\rbrace$ and $B=\lbrace\lambda\ge\lambda_n\rbrace$, both of positive stationary probability. Let $h_A(k)=1$ if the last visit to $A\cup B$ at or before time $k$ was to $A$, and $0$ otherwise. An exit from $A$ is a time $k$ with $X_{k-1}\in A$ and $\lambda(X_k)\ge\lambda_0$; the excursion that starts there ends at the next visit to $A\cup B$. Almost surely the following limits exist as the number of steps $K\to\infty$:

- the rate constant $k_{AB}$, the number of transitions from $A$ to $B$ divided by the number of steps with $h_A=1$;
- the flux $\Phi_{A,0}$, the number of exits from $A$ divided by the number of steps with $h_A=1$;
- for $0\le i<n$, the crossing probability $P_A(\lambda_{i+1}\mid\lambda_i)$, the number of excursions from $A$ reaching $\lbrace\lambda\ge\lambda_{i+1}\rbrace$ before returning to $A$ divided by the number reaching $\lbrace\lambda\ge\lambda_i\rbrace$, whenever the latter rate is positive.

If $k_{AB}>0$, then every crossing probability is well defined and

$$
k_{AB}=\Phi_{A,0}\prod_{i=0}^{n-1}P_A(\lambda_{i+1}\mid\lambda_i).
$$

Moreover $P_A(\lambda_{i+1}\mid\lambda_i)$ equals the probability that the chain started from the stationary distribution of first-crossing points of $\lbrace\lambda\ge\lambda_i\rbrace$ by excursions from $A$ reaches $\lbrace\lambda\ge\lambda_{i+1}\rbrace$ before $A$. Transition interface sampling estimates each factor as an average over a path ensemble sampled by an ergodic Markov chain Monte Carlo method, and forward flux sampling estimates the product by sequentially firing trial trajectories from stored crossing points.

## Context

Interface-based path sampling methods compute rate constants of rare events such as nucleation, protein folding and biochemical switching, whose direct simulation is out of reach. The factorization reduces a vanishingly small transition probability to a product of moderate conditional probabilities.

## Depends on

None.

## Proof depends on

None.

## Expansion

Transitions from $A$ to $B$ are in one-to-one correspondence with excursions from $A$ that enter $B$ before returning to $A$, so $k_{AB}=\Phi_{A,0}\cdot(N_n/N_0)$, where $N_i$ is the asymptotic rate of excursions reaching $\lbrace\lambda\ge\lambda_i\rbrace$ before returning to $A$ and $N_0$ is the rate of exits. Because $\lambda_{i+1}>\lambda_i$, an excursion reaching $\lbrace\lambda\ge\lambda_{i+1}\rbrace$ has already reached $\lbrace\lambda\ge\lambda_i\rbrace$, so $N_{i+1}\le N_i$, positivity of $N_n$ makes every $N_i$ positive, and $N_n/N_0$ telescopes into the product. Existence of the limits and the identification of each ratio with a probability under the stationary first-crossing distribution follow from the ergodic theorem for positive Harris chains applied to excursion functionals and the strong Markov property at first-crossing times. Prerequisites: ergodic theorems for additive functionals of Harris chains, regenerative excursion decompositions, and stationarity of the embedded crossing-point chain.

## Sources

- T. S. van Erp, D. Moroni, P. G. Bolhuis, A novel path sampling method for the calculation of rate constants, J. Chem. Phys. 118 (2003) 7762-7774. [doi:10.1063/1.1562614](https://doi.org/10.1063/1.1562614)
- R. J. Allen, P. B. Warren, P. R. ten Wolde, Sampling rare switching events in biochemical networks, Phys. Rev. Lett. 94 (2005) 018104. [doi:10.1103/PhysRevLett.94.018104](https://doi.org/10.1103/PhysRevLett.94.018104)
