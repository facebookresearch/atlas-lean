# The MLE as the stable steady state of G_Λ,c

This page concerns using the mass-action system $G_{\Lambda,c}$ to compute the maximum likelihood estimate of count data in a log-affine model. It asks which steady state of the system is this estimate, and how the conservation laws of the system relate to the model.

Let $A = (a_1,\dots,a_m) \in \mathbb{Z}^{d \times m}$ be a design matrix with columns $a_j$ and with $\mathbb{1} = (1,\dots,1)$ in its row span $\operatorname{row}(A)$, and let $c \in \mathbb{R}^m_{>0}$. For vectors $x, y$ write $x^y = x_1^{y_1} \cdots x_m^{y_m}$ (with $0^0 = 1$) and $t^{a_j} = t_1^{a_{1j}} \cdots t_d^{a_{dj}}$. The logarithm acts componentwise. Let $\Delta_{m-1} = \{p \in \mathbb{R}^m_{\ge 0} : p_1 + \dots + p_m = 1\}$ be the probability simplex and $\operatorname{int} \Delta_{m-1}$ its interior. The *log-affine model* is

$$\mathcal{M}_{A,c} = \{p \in \operatorname{int} \Delta_{m-1} : \log p \in \log c + \operatorname{row}(A)\},$$

the probability vectors in the scaled positive toric variety $\mathcal{X}_{A,c} = \{(c_1 t^{a_1}, \dots, c_m t^{a_m}) : t \in \mathbb{R}^d_{>0}\}$. Let $\ker(A)$ be the right kernel of $A$ over $\mathbb{R}$, and let $\ker_{\mathbb{Z}}(A)$ be its set of integer vectors.

For counts $u \in \mathbb{R}^m_{\ge 0} \setminus \{0\}$, let $u_+ = u_1 + \dots + u_m$ and $\bar u = u / u_+$. The *maximum likelihood estimate (MLE)* of $u$ in $\mathcal{M}_{A,c}$ is the point $\hat p \in \mathcal{M}_{A,c}$ that maximizes the likelihood $p_1^{u_1} \cdots p_m^{u_m}$. Birch's theorem says that if $(\bar u + \ker A)_{>0} \ne \emptyset$ there is a unique $\hat p$ in the closure of $\mathcal{X}_{A,c}$ with $A \hat p = A \bar u$; it is positive and is the MLE of $u$ in $\mathcal{M}_{A,c}$.

**Construction.** For a finite set $\Lambda \subseteq \ker_{\mathbb{Z}}(A)$ spanning $\ker(A)$, write $\gamma = \gamma^+ - \gamma^-$ with $\gamma^\pm \ge 0$ of disjoint support and let $G_{\Lambda,c}$ be the mass-action system on species $X_1,\dots,X_m$ with the reversible reactions

$$\gamma^-_1 X_1 + \dots + \gamma^-_m X_m \;\underset{c^{\gamma^-}}{\overset{c^{\gamma^+}}{\rightleftharpoons}}\; \gamma^+_1 X_1 + \dots + \gamma^+_m X_m, \qquad \gamma \in \Lambda,$$

so that $\dot x = \sum_{\gamma \in \Lambda} \big(c^{\gamma^+} x^{\gamma^-} - c^{\gamma^-} x^{\gamma^+}\big)\, \gamma$.

A *steady state* is a point where the right-hand side of this ODE is zero. The *stoichiometric subspace* $S$ of the system is the span of its reaction vectors. For a point $x_0$, the *positive compatibility class* is $(x_0 + S)_{>0} = \{x_0 + s : s \in S\} \cap \mathbb{R}^m_{>0}$. A *conservation law* is a linear form $w \cdot x$ that stays constant along every trajectory; such forms are given by the vectors $w \in S^\perp$. A steady state is *asymptotically stable* when trajectories that start near it stay near it and converge to it.

**Theorem.** The stoichiometric subspace of $G_{\Lambda,c}$ is $\ker(A)$, so the rows of $A$ are conservation laws (the sufficient statistics). If $(\bar u + \ker A)_{>0} \ne \emptyset$, the MLE $\hat p$ of $u$ is the unique steady state of $G_{\Lambda,c}$ in the positive compatibility class $(\bar u + \ker A)_{>0}$, and it is asymptotically stable.

## Depends on

- [Birch's theorem, existence](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/exists-pos-sub-mem-log-orthogonal.md)
- [Birch's theorem, uniqueness](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/eq-of-sub-mem-log-orthogonal.md)
- [Horn-Jackson: the positive equilibria](../../reaction-network-structure/complex-balancing-and-the-deficiency-zero-theore/positive-equilibria-eq.md)
- [Detailed balance and toric steady states of G_Λ,c](detailed-balance-and-toric-steady-states-of-g-c.md)

## Proof depends on

None.

## Expansion

Detailed-balanced systems have all positive steady states detailed balanced, one per compatibility class, each locally asymptotically stable, with the free energy as Lyapunov function. Starting the network at the normalized data $\bar u$, conservation of $A x$ keeps the trajectory in the class whose unique steady state satisfies Birch's conditions, so the network "computes" the MLE as its equilibrium.

## Sources

- Oskar Henriksson, Carlos Améndola, Jose Israel Rodriguez, Polly Y. Yu, "Maximum likelihood estimation of log-affine models using detailed-balanced reaction networks", *Journal of Mathematical Biology* 91(4) (2025), 34, Theorem 4.6 and Remark 4.3, <https://doi.org/10.1007/s00285-025-02262-5> (preprint arXiv:2411.07986).
