# Consensus and multi-cluster equilibria in causal and graph-masked self-attention

Under causal self-attention on $\mathbb{S}^{d-1}$, the first token is stationary and acts as an anchor to which subsequent tokens collapse, whereas disconnected autonomous subgraphs obstruct global consensus.

Let $d \ge 2$, $n \ge 2$, and $\beta \ge 0$, and consider the identity-value graph-masked continuous-time self-attention ODE on a directed graph $G = ([n], E)$ with nonempty out-neighborhoods $N(i)$.

1. **Causal masking collapse to the initial token.** For the causal mask $N(i) = \{1, \dots, i\}$, token $1$ satisfies $x_1(t) = x_1(0)$ for all $t \ge 0$. Whenever $x_1(0), \dots, x_n(0)$ lie in the open hemisphere $\{z \in \mathbb{S}^{d-1} : \langle z, x_1(0) \rangle > 0\}$ (or for generic initializations under the hypotheses of Karagodin et al., NeurIPS 2024, Theorem 1), every token converges to the first token: $\lim_{t \to +\infty} x_k(t) = x_1(0)$ for all $k \in \{1, \dots, n\}$.

2. **Obstruction from disjoint closed subgraphs.** Suppose $G$ contains two disjoint nonempty closed subsets $C_1, C_2 \subseteq [n]$ (meaning $N(i) \subseteq C_r$ for every $i \in C_r$, $r \in \{1, 2\}$; in particular, any two distinct terminal strongly connected components are disjoint closed sets). Pick distinct unit vectors $p_1, p_2 \in \mathbb{S}^{d-1}$ and an opening angle $\theta \in (0, \pi / 2)$ with $2\theta < \arccos\langle p_1, p_2 \rangle$ so that the closed spherical caps $K_r = \{z \in \mathbb{S}^{d-1} : \langle z, p_r \rangle \ge \cos\theta\}$ ($r = 1, 2$) are disjoint. Whenever $C_r$ is initialized inside the positive-measure open cap $\{z : \langle z, p_r \rangle > \cos\theta\}$ for $r = 1, 2$, the autonomous subsystem on $C_r$ keeps $t \mapsto \min_{i \in C_r} \langle x_i(t), p_r \rangle$ nondecreasing (by the same tangency argument as open-hemisphere clustering), so $x_i(t) \in K_r$ for all $i \in C_r$ and all $t \ge 0$. Because $K_1 \cap K_2 = \emptyset$, global consensus fails on a set of initializations of strictly positive Riemannian measure; hence global consensus from generic initializations requires $G$ to have a unique terminal strongly connected component.

## Depends on

- [Masked and directed-graph self-attention ODE](masked-graph-self-attention-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)

## Proof depends on

- [Masked and directed-graph self-attention ODE](masked-graph-self-attention-ode.md)
- [Open-hemisphere invariance and exponential clustering for spherical self-attention](open-hemisphere-exponential-clustering.md)
- [Exponential collapse and antipodal instability for two-token self-attention](two-token-exponential-collapse-and-antipodal-instability.md)

## Sources

- N. Karagodin, B. Geshkovski, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Theorem 1 and Section 3. <https://doi.org/10.52202/079017-3673>
- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 7.3. <https://doi.org/10.1090/bull/1863>
