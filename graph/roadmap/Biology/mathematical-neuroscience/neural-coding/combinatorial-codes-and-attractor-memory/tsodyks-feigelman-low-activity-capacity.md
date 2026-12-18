# Tsodyks-Feigelman enhanced storage capacity at low activity level

In networks of binary neurons storing sparse patterns of activity $a$ with the covariance rule and an optimal threshold, the storage capacity diverges like $1/(2a|\ln a|)$ as $a \to 0$, so sparse coding stores many more patterns.

Let $p = \alpha N$ patterns $\xi^\mu \in \{0,1\}^N$ have i.i.d. entries with $\mathbb{P}(\xi_i^\mu = 1) = a \in (0,1)$, stored by the covariance rule $J_{ij} = \frac{1}{N a (1-a)} \sum_\mu (\xi_i^\mu - a)(\xi_j^\mu - a)$, and let neurons update by $s_i \mapsto \Theta(\sum_j J_{ij} s_j - \theta)$ with a threshold $\theta$ chosen optimally; let $\alpha_c(a)$ be the critical load for retrieval in the mean-field theory.

**Theorem (Tsodyks and Feigel'man, 1988).** Under the hypotheses above,

$$
\alpha_c(a) \sim \frac{1}{2 a |\ln a|} \qquad (a \to 0) ,
$$

and the information stored per synapse at capacity tends to $1/(2\ln 2)$ bits, a finite fraction of the maximum; dense coding $a = 1/2$ recovers a capacity of the order of the Hopfield value.

## Depends on

None.

## Proof depends on

- [Amit–Gutfreund–Sompolinsky thermodynamic storage capacity of the Hopfield network](../../hopfield-networks/hopfield-energy-and-capacity/amit-gutfreund-sompolinsky-hopfield-capacity.md)
- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Covariance rule for sparse patterns and the optimal threshold.
2. Mean-field retrieval equations at low activity.
3. Asymptotics of the capacity and the information per synapse as a -> 0.

## Sources

- [M. V. Tsodyks and M. V. Feigel'man, *The enhanced storage capacity in neural networks with low activity level*, Europhys. Lett. 6 (1988), 101-105](https://doi.org/10.1209/0295-5075/6/2/002)
