# Weakly robust Turing complete smooth gradient field on the plane

There exist a smooth function $f \colon \mathbb{R}^2 \to \mathbb{R}$ and a smooth function $\varepsilon \colon \mathbb{R}^2 \to (0, 1)$ such that every smooth vector field $Y$ on $\mathbb{R}^2$ satisfying

$$
\bigl|Y(x, y) - \nabla_{\mathbb{R}^2} f(x, y)\bigr| \le \varepsilon(x, y) \qquad \text{for all } (x, y) \in \mathbb{R}^2
$$

is [Turing complete](turing-complete-vector-fields.md).

## Depends on

- [Turing complete vector fields](turing-complete-vector-fields.md)

## Proof depends on

None.

## Expansion

- Prove that there exists a universal Turing machine $T$ with step map $\Delta$ on its configurations (used without proof in Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 2.2, p. 7).
- Define the configuration encoding map $\phi(q, t) \in [0, 1]$ assigning a real code to each configuration $(q, t)$ of $T$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 2.2, p. 7).
- Define the family of pairwise disjoint open intervals $I_{(q, t)} \subset [0, 1]$ centered at $\phi(q, t)$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 2.2, p. 8).
- Define the shifted configuration intervals $I_{(q, t)}^i = I_{(q, t)} + 2i \subset [2i, 2i + 1]$ for $i \ge 0$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 4, p. 11).
- Define the initial points $p_0^i = (c_i + 2i, 0) \in \mathbb{R}^2$ for an enumeration $(c_i)_{i \ge 0}$ of the input configurations of $T$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 4, p. 11).
- Define for a fixed small $\varepsilon_0 > 0$ the open configuration boxes $I_{(q, t)}^i \times (l - \varepsilon_0/2, l + \varepsilon_0/2) \subset \mathbb{R}^2$ for $l \ge 0$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 4, Definition 11, p. 11).
- Prove that there exists a smooth function $f \colon \mathbb{R}^2 \to \mathbb{R}$ whose gradient field $X = \nabla_{\mathbb{R}^2} f$ sends the trajectory from each initial point $p_0^i$ through the configuration boxes $I_{\Delta^l(c_i)}^i \times (l - \varepsilon_0/2, l + \varepsilon_0/2)$ for all $l \ge 0$ with normal contraction across each strip (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Sections 4.1–4.2, Proposition 15, pp. 11–18).
- Prove that for $X = \nabla_{\mathbb{R}^2} f$ as in the preceding step, there exists a smooth function $\varepsilon \colon \mathbb{R}^2 \to (0, 1)$ such that for every smooth vector field $Y$ satisfying $|Y - X| \le \varepsilon$ on $\mathbb{R}^2$, the trajectory of $Y$ starting at $p_0^i$ intersects every strip $\{|y - l| < \varepsilon_0/2\}$ ($l \ge 0$) inside $I_{\Delta^l(c_i)}^i \times (l - \varepsilon_0/2, l + \varepsilon_0/2)$ (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 4.3, Proposition 18, pp. 19–22).
- Prove that if every trajectory of a smooth vector field $Y$ on $\mathbb{R}^2$ starting at $p_0^i$ meets each strip $\{|y - l| < \varepsilon_0/2\}$ only inside $I_{\Delta^l(c_i)}^i \times (l - \varepsilon_0/2, l + \varepsilon_0/2)$, then $Y$ is Turing complete (Cardona, Miranda, and Peralta-Salas 2023, arXiv:2111.03559v3, Section 4.3, proof of Theorem 20, pp. 23–24).

## Sources

- Robert Cardona, Eva Miranda, and Daniel Peralta-Salas, "Computability and Beltrami fields in Euclidean space", *Journal de Mathématiques Pures et Appliquées* 169, 2023, pp. 50–81, <https://doi.org/10.1016/j.matpur.2022.11.007>; read as arXiv:2111.03559v3, <https://arxiv.org/abs/2111.03559v3>: Section 4, Theorem 10, pp. 10–11, and Sections 4.1–4.3, pp. 11–24.
