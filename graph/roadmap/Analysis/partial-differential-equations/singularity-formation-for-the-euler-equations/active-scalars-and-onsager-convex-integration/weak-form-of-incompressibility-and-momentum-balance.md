# Weak form of incompressibility and momentum balance

Let $v : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}^n$ be a velocity and $F$ a momentum flux, a function on $\mathbb{R}^n \times \mathbb{R}$ with values in the real $n \times n$ matrices. The pair $(v, F)$ solves the system

$$
\operatorname{div} v = 0, \qquad \partial_t v + \operatorname{div} F = 0, \qquad (\operatorname{div} F)_i = \sum_j \partial_j F_{ij},
$$

*in the weak form* if $v$ and $F$ are locally integrable and, for every smooth function $\varphi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ with compact support,

$$
\int \sum_j v_j \, \partial_j \varphi \, dx \, dt = 0, \qquad \int \Big( v_i \, \partial_t \varphi + \sum_j F_{ij} \, \partial_j \varphi \Big) \, dx \, dt = 0 \quad (i = 1, \dots, n).
$$
