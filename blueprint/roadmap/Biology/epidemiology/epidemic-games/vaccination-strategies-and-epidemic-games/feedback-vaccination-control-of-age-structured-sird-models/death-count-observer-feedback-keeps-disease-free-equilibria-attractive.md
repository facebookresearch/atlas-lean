# Death-count observer feedback keeps the disease-free equilibria attractive

This page concerns an age-structured SIRD epidemic model in which only the deaths of each age class are measured. It asks whether a vaccination feedback driven by a high-gain observer of the state, rather than by the state itself, still makes the epidemic die out.

**Model.** With $n$ age classes, the susceptible, infected, recovered and deceased counts satisfy, for $k = 1,\dots,n$,

$$\dot S_k = -\lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - p_k\theta_k S_k, \qquad \dot I_k = \lambda S_k\sum_{j=1}^n \frac{M_{kj}I_j}{N_j} - (\gamma_{R_k} + \gamma_{D_k})I_k,$$

$$\dot R_k = \gamma_{R_k}I_k + p_k\theta_k S_k, \qquad \dot D_k = \gamma_{D_k}I_k,$$

where $M_{kj} \in [0, N_j]$ is the contact rate between classes, $\lambda$ the transmission probability, $\gamma_{R_k}, \gamma_{D_k} \in [0, 1]$ recovery and death rates, $N_k$ the (constant) class size, and $\theta_k(t)$ a vaccination rate with efficacy $p_k$. A dot denotes the derivative in time $t \ge 0$. The box of admissible states is $B = \{0 \le S_k \le N_k,\ 0 \le I_k \le N_k,\ 0 \le R_k \le N_k,\ 0 \le D_k \le N_k,\ k = 1,\dots,n\} \subset \mathbb{R}^{4n}$.

**Death-count coordinates.** Only the deaths $y_k = D_k$ of each class are measured. Write $C_{kj} = M_{kj}/N_j$ and $\tilde C_{kj} = C_{kj}/\gamma_{D_j}$, and change variables to

$$z_{1k} = D_k, \qquad z_{2k} = \gamma_{D_k} I_k, \qquad z_{3k} = \gamma_{D_k}\Big(\lambda S_k\sum_{j=1}^n C_{kj}I_j - (\gamma_{R_k} + \gamma_{D_k})I_k\Big),$$

with $z = (z_{11}, z_{21}, z_{31}, \dots, z_{1n}, z_{2n}, z_{3n})$ ranging over the image $Z \subset \mathbb{R}^{3n}$ of $B$. Where $\sum_j \tilde C_{kj} z_{2j} \ne 0$ the change is inverted by $D_k = z_{1k}$, $I_k = z_{2k}/\gamma_{D_k}$ and $S_k = (z_{3k} + (\gamma_{R_k} + \gamma_{D_k})z_{2k})/(\gamma_{D_k}\lambda\sum_j \tilde C_{kj} z_{2j})$. In these coordinates the model reads $\dot z_{1k} = z_{2k}$, $\dot z_{2k} = z_{3k}$ and $\dot z_{3k} = \phi_k(z, u)$, with $\phi_k(z, u) = 0$ if $z_{2j} = z_{3j} = 0$ for all $j$ and otherwise

$$\phi_k(z, u) = \big(z_{3k} + (\gamma_{R_k} + \gamma_{D_k}) z_{2k}\big)\Bigg(\frac{\sum_j \tilde C_{kj} z_{3j}}{\sum_j \tilde C_{kj} z_{2j}} - \lambda\sum_{j=1}^n \tilde C_{kj} z_{2j} - p_k u_k\Bigg) - (\gamma_{R_k} + \gamma_{D_k}) z_{3k}.$$

Here the input is $u_k(z) = \bar\theta_{\mathrm{sat}_k}(z)$ for $z \in Z$ and $u_k(z) = 0$ otherwise, where $\bar\theta_{\mathrm{sat}_k}$ is the saturated feedback of [the saturated vaccination feedback](saturated-vaccination-feedback-keeps-disease-free-equilibria-attractive.md), with the same gains, expressed in $z$ through the inverse change of variables. Write $\dot z = \mathcal A z + \mathcal B\phi(z, u(z))$ and $y = \mathcal H z$, where $\mathcal A$, $\mathcal B$ and $\mathcal H$ are block diagonal with $n$ blocks $\tilde A = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}$, $\tilde B = (0, 0, 1)^{\mathsf T}$ and $\tilde H = (1, 0, 0)$.

**High-gain observer.** For $\epsilon > 0$ the observer is

$$\dot{\hat z}(t) = \mathcal A\hat z(t) + \mathcal B\phi\big(\hat z(t), u(\hat z(t))\big) + G\big(y(t) - \mathcal H\hat z(t)\big),$$

with gain $G = \operatorname{blockdiag}(G_1, \dots, G_n)$, $G_i = (\beta^i_1/\epsilon,\ \beta^i_2/\epsilon^2,\ \beta^i_3/\epsilon^3)^{\mathsf T}$, where the roots of $s^3 + \beta^i_1 s^2 + \beta^i_2 s + \beta^i_3$ lie in the open left half-plane for $i = 1, \dots, n$. The model is closed with the observer-based output feedback $u(\hat z)$.

**Theorem.** There is $\tilde\epsilon^\star > 0$ such that for every $0 < \epsilon \le \tilde\epsilon^\star$ the equilibrium set $\tilde Z^\star = \{\tilde z \in Z : \tilde z_{2k} = \tilde z_{3k} = 0,\ k = 1, \dots, n\}$ of the model under the observer-based output feedback is asymptotically stable and pointwise attractive.

## Depends on

- [Saturated vaccination feedback keeps the disease-free equilibria attractive](saturated-vaccination-feedback-keeps-disease-free-equilibria-attractive.md)

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481 (2024), Section V, equations (20)–(29) (the death-count coordinates and the observer) and Theorem 3, <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
