# Consensus in causal self-attention

Under causal self-attention on $\mathbb{S}^{d-1}$, the first token is stationary and acts as an anchor to which subsequent tokens collapse.

Let $d \ge 2$, $n \ge 2$, and $\beta \ge 0$, and consider the identity-value graph-masked continuous-time self-attention ODE on a directed graph $G = ([n], E)$ with nonempty out-neighborhoods $N(i)$.

1. **Causal masking collapse to the initial token.** For the causal mask $N(i) = \{1, \dots, i\}$, token $1$ satisfies $x_1(t) = x_1(0)$ for all $t \ge 0$. Whenever $x_1(0), \dots, x_n(0)$ lie in the open hemisphere $\{z \in \mathbb{S}^{d-1} : \langle z, x_1(0) \rangle > 0\}$ (or for generic initializations under the hypotheses of Karagodin, Polyanskiy, and Rigollet, NeurIPS 2024, Theorem 4.1), every token converges to the first token: $\lim_{t \to +\infty} x_k(t) = x_1(0)$ for all $k \in \{1, \dots, n\}$.

## Depends on

- [Masked and directed-graph self-attention ODE](masked-graph-self-attention-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Proof depends on

- [Masked and directed-graph self-attention ODE](masked-graph-self-attention-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)
- [Exponential collapse of two non-antipodal tokens under self-attention](two-token-exponential-collapse-and-antipodal-instability.md)

## Sources

- N. Karagodin, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 4, Theorem 4.1. <https://doi.org/10.52202/079017-3673>
