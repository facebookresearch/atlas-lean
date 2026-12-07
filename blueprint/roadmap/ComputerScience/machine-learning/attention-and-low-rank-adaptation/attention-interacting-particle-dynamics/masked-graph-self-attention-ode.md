# Masked and directed-graph self-attention ODE

Restricting softmax interactions to the out-neighborhoods of a directed graph $G = ([n], E)$ defines masked and causal continuous-time self-attention dynamics on $(\mathbb{S}^{d-1})^n$.

Let $d \ge 2$ and $n \ge 2$, let $\beta \ge 0$, and let $G = (V, E)$ be a directed graph on vertex set $V = \{1, \dots, n\}$ such that every vertex $i \in V$ has a nonempty neighborhood $N(i) = \{j \in V : (i, j) \in E\} \ne \emptyset$ (in particular, the **causal mask** takes $N(i) = \{1, \dots, i\}$, which always contains $i$ and is nonempty).

For identity query, key, and value projections $Q = K = V = I_d$, define the $G$-masked softmax attention weights

$$
A_{ij}^{G}(x) = \frac{e^{\beta \langle x_i, x_j \rangle}}{\sum_{k \in N(i)} e^{\beta \langle x_i, x_k \rangle}} \quad (j \in N(i)), \qquad A_{ij}^{G}(x) = 0 \quad (j \notin N(i)).
$$

Because $N(i) \ne \emptyset$ and every exponential is strictly positive, the denominator $Z_{\beta, i}^{G}(x) = \sum_{k \in N(i)} e^{\beta \langle x_i, x_k \rangle}$ is strictly positive for all $x \in (\mathbb{S}^{d-1})^n$. The **graph-masked continuous-time self-attention ODE** is

$$
\dot{x}_i(t) = \mathbf{P}_{x_i(t)^\perp}\!\left(\sum_{j \in N(i)} A_{ij}^{G}(x(t))\, x_j(t)\right), \qquad i \in \{1, \dots, n\}.
$$

When $G$ is the complete directed graph with self-loops ($N(i) = [n]$), this reduces to the unmasked identity-value SA ODE; when $N(i) = \{1, \dots, i\}$, token $1$ has $N(1) = \{1\}$ and therefore satisfies $\dot{x}_1(t) = \mathbf{P}_{x_1(t)^\perp}(x_1(t)) = 0$.

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 7.3 (causal masking). <https://doi.org/10.1090/bull/1863>
- N. Karagodin, B. Geshkovski, Y. Polyanskiy, and P. Rigollet, *Clustering in causal attention masking*, Advances in Neural Information Processing Systems 37 (NeurIPS 2024), Section 2. <https://doi.org/10.52202/079017-3673>
