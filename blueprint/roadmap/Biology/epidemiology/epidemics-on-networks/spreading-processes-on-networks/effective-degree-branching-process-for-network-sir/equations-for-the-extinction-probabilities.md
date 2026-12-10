# Equations for the extinction probabilities

This page is about the probability that the effective-degree branching process approximating an early SIR epidemic on a configuration-model network has died out by a given time. It answers which system of differential equations these probabilities, one for each type of the initial infective, satisfy.

**Model.** $N$ individuals form a configuration-model network with degree law $p_k = \mathbb{P}(D = k)$, $k \le k_{\max}$, where $D$ is the degree of a typical individual, with mean $\mu_D$ and size-biased law $\tilde p_k = k p_k/\mu_D$ (the degree $\tilde D$ of a neighbor). Infectives recover at rate $\gamma$ and transmit along each edge to a susceptible neighbor at rate $\tau$. Building the network as the epidemic progresses, an infective of type $k$ is one with $k$ unpaired stubs. For large $N$ the early epidemic is a continuous-time multitype branching process $\mathbf{Z}(t) = (Z_k(t))_{k \le k_{\max}}$: a type-$k$ individual recovers at rate $\gamma$, and at rate $\tau k$ it uses a stub, becoming type $k-1$ and creating a new infective of type $l$ with probability $\tilde p_{l+1}$ (its remaining stubs). Types range over $\{0, 1, \dots, k_{\max}\}$, and $\tilde p_{k_{\max}+1} = 0$.

**Extinction probabilities.** For a type $j$, $Z^{(j)}(t)$ is the total number of individuals alive at time $t$ when the process starts from one individual of type $j$, and $\pi_j(t) = \mathbb{P}(Z^{(j)}(t) = 0)$ is the probability that this process is extinct at time $t$. In the equations below, $\pi_j$ stands for $\pi_j(t)$. So $\pi_k$, $\pi_{k-1}$ and $\pi_l$ are the probabilities of extinction by time $t$ for one initial infective of type $k$, of type $k-1$ and of type $l$, respectively. For $k = 0$ the term containing $\pi_{k-1}$ has the factor $\tau k = 0$ and is zero. $\frac{d}{dt}$ is the derivative in $t$.

**Theorem.** The probabilities $\pi_k(t) = \mathbb{P}(Z^{(k)}(t) = 0)$ solve $\frac{d}{dt}\pi_k = -(\gamma + \tau k)\pi_k + \gamma + \tau k\,\pi_{k-1}\sum_{l=0}^{k_{\max}-1}\tilde p_{l+1}\pi_l$ for every type $k \in \{0, 1, \dots, k_{\max}\}$, with all $\pi_j$ evaluated at time $t$.

## Depends on

- [Generation sizes of the branching process](../../../stochastic-epidemic-models/branching-process-approximation-of-early-epidemi/bp-size.md)

## Proof depends on

None.

## Expansion

The extinction equations are the backward equations $\pi_k' = -\omega_k\pi_k + \omega_k P_k(\boldsymbol\pi)$ with event rate $\omega_k = \gamma + \tau k$ and offspring generating function $P_k(\mathbf{s}) = \omega_k^{-1}\big(\gamma + \tau k\,s_{k-1}\sum_{l=0}^{k_{\max}-1}\tilde p_{l+1}s_l\big)$, where $\boldsymbol\pi = (\pi_0, \dots, \pi_{k_{\max}})$.

## Sources

- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", Journal of Mathematical Biology 75 (2017), 577–619, <https://doi.org/10.1007/s00285-016-1092-3>. Published version of arXiv:1601.07415, cited next; locators there refer to the arXiv version.
- Frank Ball, Thomas House, "Heterogeneous network epidemics: real-time growth, variance and extinction of infection", arXiv (2016). Section 7, the differential equations for the extinction probabilities $\pi_k(t)$. <https://doi.org/10.48550/arXiv.1601.07415>
