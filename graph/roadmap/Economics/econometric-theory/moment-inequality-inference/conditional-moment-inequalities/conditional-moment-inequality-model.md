# Conditional moment inequality models and instrument functions

Let $W_i = (Y_i', X_i')'$, $i \ge 1$, be independent and identically distributed with distribution $F$, where $X_i \in \mathbb{R}^{d_x}$, and let $m_j(\cdot, \theta)$, $j = 1, \dots, k$ with $k = p + v$, be known real moment functions indexed by $\theta \in \Theta \subseteq \mathbb{R}^{d_\theta}$; write $m = (m_1, \dots, m_k)'$.

- The *identified set* of the conditional moment inequality/equality model is

    $$\Theta_F = \{\theta \in \Theta : E_F(m_j(W_i, \theta) \mid X_i) \ge 0 \text{ a.s. for } j \le p \text{ and } E_F(m_j(W_i, \theta) \mid X_i) = 0 \text{ a.s. for } p < j \le k\}.$$

- For a collection $\mathcal{G}$ of *instrument functions* $g = (g_1, \dots, g_k)'$ of $x \in \mathbb{R}^{d_x}$, the identified set of the unconditional model is

    $$\Theta_F(\mathcal{G}) = \{\theta \in \Theta : E_F\, m_j(W_i, \theta) g_j(X_i) \ge 0 \text{ for } j \le p \text{ and } = 0 \text{ for } p < j \le k, \text{ for all } g \in \mathcal{G}\}.$$

    Here the expectations $E_F\, m_j(W_i, \theta) g_j(X_i)$ are assumed to exist, as in the source.

- *Countable hypercubes.* When $X_i$ takes values in $[0, 1]^{d_x}$ (after a one-to-one transformation of each coordinate), and $r_0$ is a positive integer,

    $$\mathcal{G}_{\text{c-cube}} = \{x \mapsto \mathbf{1}(x \in C_{a,r}) \cdot \mathbf{1}_k\}, \qquad C_{a,r} = \prod_{u=1}^{d_x} \Bigl(\frac{a_u - 1}{2r}, \frac{a_u}{2r}\Bigr],$$

    over $a_u \in \{1, \dots, 2r\}$ and $r = r_0, r_0 + 1, \dots$, where an interval with $a_u = 1$ also contains its left endpoint $0$, and $\mathbf{1}_k$ is the $k$-vector of ones.

- *Boxes.* For $\bar r \in (0, \infty]$,

    $$
    \mathcal{G}_{\text{box}} = \{x \mapsto \mathbf{1}(x \in C_{x_0, r}) \cdot \mathbf{1}_k\}
    $$

    with $C_{x_0, r} = \prod_{u=1}^{d_x} (x_{0,u} - r_u, x_{0,u} + r_u]$ over centers $x_0 \in \mathbb{R}^{d_x}$ and half-widths $r_u \in (0, \bar r)$.

## Depends on

- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- D. W. K. Andrews and X. Shi, "Inference based on conditional moment inequalities", *Econometrica* 81(2):609–666, 2013, <https://doi.org/10.3982/ECTA9370>: Section 2.1 with equations (2.1)–(2.2) and (2.4), Section 3.1 with equations (3.1)–(3.2), and Section 3.3 with Examples 1–2, equations (3.12)–(3.13) and footnote 13.
