# Detailed balance and toric steady states of G_Λ,c

This page concerns the mass-action system $G_{\Lambda,c}$ built from a spanning set of the integer kernel of a design matrix. It asks whether this system is detailed-balanced, and which positive concentration vectors are its steady states.

Let $A = (a_1,\dots,a_m) \in \mathbb{Z}^{d \times m}$ be a design matrix with columns $a_j$ and with $\mathbb{1} = (1,\dots,1)$ in its row span $\operatorname{row}(A)$, and let $c \in \mathbb{R}^m_{>0}$. For vectors $x, y$ write $x^y = x_1^{y_1} \cdots x_m^{y_m}$ (with $0^0 = 1$) and $t^{a_j} = t_1^{a_{1j}} \cdots t_d^{a_{dj}}$. The logarithm and the quotient $x/c$ act componentwise. The *scaled positive toric variety* is

$$\mathcal{X}_{A,c} = \{(c_1 t^{a_1}, \dots, c_m t^{a_m}) : t \in \mathbb{R}^d_{>0}\} \subseteq \mathbb{R}^m_{>0}.$$

Let $\ker(A)$ be the right kernel of $A$ over $\mathbb{R}$, and let $\ker_{\mathbb{Z}}(A)$ be its set of integer vectors.

**Construction.** For a finite set $\Lambda \subseteq \ker_{\mathbb{Z}}(A)$ spanning $\ker(A)$, write $\gamma = \gamma^+ - \gamma^-$ with $\gamma^\pm \ge 0$ of disjoint support and let $G_{\Lambda,c}$ be the mass-action system on species $X_1,\dots,X_m$ with the reversible reactions

$$\gamma^-_1 X_1 + \dots + \gamma^-_m X_m \;\underset{c^{\gamma^-}}{\overset{c^{\gamma^+}}{\rightleftharpoons}}\; \gamma^+_1 X_1 + \dots + \gamma^+_m X_m, \qquad \gamma \in \Lambda,$$

so that $\dot x = \sum_{\gamma \in \Lambda} \big(c^{\gamma^+} x^{\gamma^-} - c^{\gamma^-} x^{\gamma^+}\big)\, \gamma$.

A *positive steady state* of $G_{\Lambda,c}$ is a point $x \in \mathbb{R}^m_{>0}$ where the right-hand side of this ODE is zero. A steady state is *detailed-balanced* when, for each reversible reaction pair, the forward and backward reaction rates are equal at that point. The system is *detailed-balanced* when it has a positive detailed-balanced steady state.

**Theorem.** $G_{\Lambda,c}$ is detailed-balanced and its set of positive steady states is exactly $\mathcal{X}_{A,c}$.

## Depends on

- [Horn-Jackson: the positive equilibria](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/positive-equilibria-eq.md)

## Proof depends on

None.

## Expansion

The detailed-balance condition for the reaction pair of $\gamma$ is $c^{\gamma^+} x^{\gamma^-} = c^{\gamma^-} x^{\gamma^+}$, i.e. $(x/c)^{\gamma} = 1$; since $\Lambda$ spans $\ker A$, this holds for all $\gamma \in \Lambda$ exactly when $\log x - \log c \in (\ker A)^\perp = \operatorname{row}(A)$, i.e. $x \in \mathcal{X}_{A,c}$. Detailed-balanced systems have all positive steady states detailed balanced.

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Theorem 4.2, <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
