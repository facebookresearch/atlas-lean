# Abelian sandpile model on a finite graph with sink

On a finite connected simple graph $G = (V, E)$ ($|V| \ge 2$) with sink $s \in V$ and $\tilde{V} = V \setminus \{s\}$, a **sandpile configuration** assigns $c(v) \in \mathbb{Z}_{\ge 0}$ chips to each $v \in \tilde{V}$. An unstable vertex ($c(v) \ge \deg_G(v)$) **topples** by transferring one chip to each neighbor via the reduced Laplacian $\Delta_s$.

## Definition

Let $G = (V, E)$ be a finite connected undirected simple graph on $|V| \ge 2$ vertices with designated sink $s \in V$, and set $\tilde{V} = V \setminus \{s\}$. Let $\Delta_s \in \mathbb{Z}^{\tilde{V} \times \tilde{V}}$ be the **reduced Laplacian** of $G$ at $s$:

$$
(\Delta_s)_{uv} = \begin{cases} \deg_G(v) & \text{if } u = v, \\ -1 & \text{if } \{u, v\} \in E, \\ 0 & \text{otherwise,} \end{cases} \qquad (u, v \in \tilde{V}).
$$

1. A **nonnegative chip configuration** is a function $c : \tilde{V} \to \mathbb{Z}_{\ge 0}$.
2. A non-sink vertex $v \in \tilde{V}$ is **unstable** in $c$ if $c(v) \ge \deg_G(v)$, and $c$ is **stable** if $0 \le c(v) < \deg_G(v)$ for every $v \in \tilde{V}$. The **maximal stable configuration** is $c_{\max}(v) = \deg_G(v) - 1$.
3. **Toppling** an unstable vertex $v \in \tilde{V}$ replaces $c$ by $T_v(c) = c - \Delta_s e_v$, where $e_v \in \mathbb{Z}^{\tilde{V}}$ is the standard basis vector at $v$: vertex $v$ loses $\deg_G(v)$ chips, each non-sink neighbor $u \in N_G(v) \cap \tilde{V}$ gains $1$ chip, and if $\{v, s\} \in E$ then $1$ chip exits into the sink $s$. A sequence of topplings $(v_1, \dots, v_k)$ is **legal** from $c$ if each $v_r$ is unstable immediately before step $r$.

## Depends on

- [Reduced Laplacian](../../../GraphTheory/algebraic-graph-theory/part-01/kirchhoff-s-matrix-tree-theorem/reduced-laplacian.md)

## Proof depends on

None.

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Section 2.1–2.2.
- R. Cori and D. Rossin, ["On the sandpile group of dual graphs"](https://doi.org/10.1006/eujc.1999.0366), *European Journal of Combinatorics* 21 (2000), no. 4, 447–459, Section 2.
