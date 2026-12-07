# Initial growth and geography of a SEPIA network

This page concerns $n$ communities that each run the SEPIA dynamics and are coupled by human mobility. It answers what the linearization of the network at the disease-free state tells about the early epidemic: how fast cases first grow, and how infections are spread across the communities in that phase.

Let $n$ communities with population sizes $N_1, \dots, N_n$ each run the
[SEPIA dynamics](sepia-compartmental-model.md), and let $X_k$ be the number of individuals of community $k$ in state $X$. For each state
$X \in \{S, E, P, I, A, R\}$ let $C^X = [C^X_{ij}]$ be a row-stochastic matrix
($\sum_j C^X_{ij} = 1$) whose entry $C^X_{ij}$ is the probability that an individual of community
$i$ in state $X$ makes contacts in community $j$. The force of infection in community $i$ is

$$\lambda_i = \sum_{j=1}^{n} C^S_{ij}\,
\frac{\sum_{Y \in \{P,I,A\}} \beta_Y \sum_{k=1}^{n} C^Y_{kj} Y_k}
{\sum_{X \in \{S,E,P,I,A,R\}} \sum_{k=1}^{n} C^X_{kj} X_k},$$

where $\beta_P$, $\beta_I$ and $\beta_A$ are the transmission rates of the presymptomatic, symptomatic and asymptomatic classes. The network system is the SEPIA equations of every community $i$, with the force of infection $\lambda$ replaced by $\lambda_i$.

The disease-free equilibrium is the state of the network system in which every community is fully susceptible ($S_i = N_i$) and every other compartment is empty. The Jacobian is the matrix of partial derivatives of the right-hand side of the network system with respect to its state variables, evaluated at this equilibrium. Its dominant eigenvalue is the eigenvalue with the largest real part.

**Theorem.** The dominant eigenvalue of the Jacobian at the disease-free equilibrium gives the initial exponential growth rate of cases, and its eigenvector gives the asymptotic geographic distribution of infections during exponential growth.

## Depends on

- [SEPIA compartmental model](sepia-compartmental-model.md)

## Proof depends on

None.

## Sources

- M. Gatto, E. Bertuzzo, L. Mari, S. Miccoli, L. Carraro, R. Casagrandi, A. Rinaldo, "Spread and
  dynamics of the COVID-19 epidemic in Italy: Effects of emergency containment measures",
  Proceedings of the National Academy of Sciences 117 (2020) 10484-10491, Materials and Methods,
  "Epidemiological Model" (dominant eigenvalue and eigenvector of the Jacobian at the disease-free equilibrium), and Results,
  <https://doi.org/10.1073/pnas.2004978117> (PMC7229754).
