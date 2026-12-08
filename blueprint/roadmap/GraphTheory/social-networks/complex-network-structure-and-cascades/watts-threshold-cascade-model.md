# Watts fractional-threshold cascade model

Let $G = (V, E)$ be a finite simple graph with vertex degrees $k_v = \deg_G(v)$ and fractional thresholds $\varphi_v \in (0, 1]$. Starting from a seed set $A_0 \subseteq V$, the **Watts threshold cascade** activates every inactive vertex $v$ with $k_v \ge 1$ once the fraction of its active neighbors reaches or exceeds $\varphi_v$.

## Definition

Let $G = (V, E)$ be a finite simple graph, let $\varphi : V \to (0, 1]$ assign a fractional threshold to each vertex, and let $A_0 \subseteq V$ be an initial set of active vertices. The synchronous **Watts threshold cascade** $(A_t)_{t \ge 0}$ is defined recursively by

$$
A_{t+1} = A_t \cup \left\{v \in V : k_v \ge 1 \text{ and } \frac{|N_G(v) \cap A_t|}{k_v} \ge \varphi_v\right\} \qquad (t \ge 0),
$$

where $N_G(v)$ is the neighborhood of $v$ and $k_v = |N_G(v)|$. Isolated vertices ($k_v = 0$) never activate unless they belong to $A_0$.

Equivalently, setting edge weights $w_{uv} = 1$ for $\{u, v\} \in E$ and absolute vertex thresholds $\theta_v = \varphi_v k_v$ (with $\theta_v = 1$ if $k_v = 0$), the Watts cascade is an irreversible monotone threshold activation process, so $A_0 \subseteq A_1 \subseteq \cdots$ terminates in at most $|V|$ steps at a unique final active set $A_\infty$. A vertex $v$ with $k_v \ge 1$ is called **vulnerable** if a single active neighbor suffices to activate it, i.e., if

$$
\frac{1}{k_v} \ge \varphi_v \iff k_v \le \left\lfloor \frac{1}{\varphi_v} \right\rfloor.
$$

## Depends on

- [Monotonicity and termination of irreversible threshold processes](../termination-of-threshold-activation-processes.md)

## Proof depends on

- [Monotonicity and termination of irreversible threshold processes](../termination-of-threshold-activation-processes.md)

## Sources

- D. J. Watts, ["A simple model of global cascades on random networks"](https://doi.org/10.1073/pnas.082090499), *Proceedings of the National Academy of Sciences* 99 (2002), no. 9, 5766–5771, Section 2.
- M. E. J. Newman, [*Networks: An Introduction*](https://doi.org/10.1093/acprof:oso/9780199206650.001.0001), Oxford University Press, 2010, Section 17.11.
