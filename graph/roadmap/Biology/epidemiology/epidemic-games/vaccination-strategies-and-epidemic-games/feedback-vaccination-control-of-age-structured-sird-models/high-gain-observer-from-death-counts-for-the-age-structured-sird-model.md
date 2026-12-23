# High-gain observer from death counts for the age-structured SIRD model

**Setting.** Consider the age-structured SIRD model with vaccination input of [Feedback-linearizing vaccination law for the age-structured SIRD model](feedback-linearizing-vaccination-law-for-the-age-structured-sird-model.md): $n$ age classes of constant sizes $N_k$, contact rates $M_{kj}$, transmission probability $\lambda$, recovery and death rates $\gamma_{R_k}, \gamma_{D_k} > 0$, efficacies $p_k$ and vaccination rates $\theta_k \ge 0$. Write $C_{kj} = M_{kj}/N_j$ and $\tilde C_{kj} = C_{kj}/\gamma_{D_j}$. Only the death counts are measured: $y_k = D_k$ for $k = 1,\dots,n$. Since the class sizes are constant, keep the equations of $S_k$, $I_k$ and $D_k$, and set

$$z_{1k} = D_k, \qquad z_{2k} = \gamma_{D_k} I_k, \qquad z_{3k} = \gamma_{D_k}\Big(\lambda S_k \sum_{j=1}^n C_{kj} I_j - (\gamma_{R_k} + \gamma_{D_k}) I_k\Big).$$

This maps the admissible states onto a set $\mathcal Z \subset \mathbb R^{3n}$, and it is invertible where $\sum_j C_{kj} I_j \ne 0$, with $D_k = z_{1k}$, $I_k = z_{2k}/\gamma_{D_k}$ and $S_k = \big(z_{3k} + (\gamma_{R_k} + \gamma_{D_k}) z_{2k}\big)/\big(\gamma_{D_k}\lambda \sum_j \tilde C_{kj} z_{2j}\big)$. In these coordinates each class is a chain of three integrators,

$$\dot z_{1k} = z_{2k}, \qquad \dot z_{2k} = z_{3k}, \qquad \dot z_{3k} = \phi_k(z, u), \qquad y_k = z_{1k},$$

that is $\dot z = Az + B\phi(z,u)$, $y = Hz$ with $A$, $B$, $H$ block diagonal with blocks $\begin{pmatrix}0&1&0\\0&0&1\\0&0&0\end{pmatrix}$, $(0,0,1)^T$ and $(1,0,0)$. Here $\phi_k$ is the time derivative of $z_{3k}$ along the model, set to $0$ when $z_{2j} = z_{3j} = 0$ for all $j$. The input is $u = (u_1,\dots,u_n)$, where $u_k(z)$ is the $k$th component of the saturated vaccination feedback of the linearizing-law page (tuned as there, with values in $[0, \theta_{\sup}]$), written in the $z$ coordinates, for $z \in \mathcal Z$, and $u_k(z) = 0$ for $z \notin \mathcal Z$. Then $u$ is Lipschitz and bounded, and $\phi$ is Lipschitz on $\mathcal Z \times [0, \theta_{\sup}]^n$. (The source's formula for $\phi_k$ prints $+\lambda \sum_j \tilde C_{kj} z_{2j}$ where differentiating $z_{3k}$ along the model gives $-\lambda \sum_j \tilde C_{kj} z_{2j}$, since $\dot S_k/S_k = -\lambda \sum_j C_{kj} I_j - p_k\theta_k$; the proof uses only the Lipschitz bound, which holds either way.)

**Theorem (observer-based output feedback).** For $i = 1,\dots,n$ let $\beta^i_1, \beta^i_2, \beta^i_3$ be such that every root of $s^3 + \beta^i_1 s^2 + \beta^i_2 s + \beta^i_3$ lies in the open left half-plane, and for $\epsilon > 0$ let $G = \operatorname{blockdiag}(G_1,\dots,G_n)$ with $G_i = \big(\beta^i_1/\epsilon,\ \beta^i_2/\epsilon^2,\ \beta^i_3/\epsilon^3\big)^T$. Consider the high-gain observer

$$\dot{\hat z} = A\hat z + B\phi\big(\hat z, u(\hat z)\big) + G\,(y - H\hat z),$$

and apply the feedback $u(\hat z)$ to the model. Then there is $\epsilon^\star > 0$ such that, for every $0 < \epsilon \le \epsilon^\star$, the set of disease-free equilibria $\{z \in \mathcal Z : z_{2k} = z_{3k} = 0,\ k = 1,\dots,n\}$ is pointwise attractive for the closed loop: every closed-loop solution with $z(0) \in \mathcal Z$ converges to a point of this set, and the estimation error $z - \hat z$ converges to $0$.

## Expansion

With the scaled estimation errors $\eta_{ik} = (z_{ik} - \hat z_{ik})/\epsilon^{3-i}$, so that $\hat z = z - D(\epsilon)\eta$ with $D(\epsilon)$ block diagonal with blocks $\operatorname{diag}(\epsilon^2, \epsilon, 1)$, the closed loop becomes

$$\dot z = Az + B\phi\big(z, u(z - D(\epsilon)\eta)\big), \qquad \epsilon\dot\eta = A_0\eta + \epsilon B\big(\phi(z, u(\hat z)) - \phi(\hat z, u(\hat z))\big),$$

where $A_0$ is block diagonal with the blocks $\begin{pmatrix}-\beta^i_1&1&0\\-\beta^i_2&0&1\\-\beta^i_3&0&0\end{pmatrix}$, which are Hurwitz. With $P$ the positive definite solution of $PA_0 + A_0^T P = -I$ and $M$ the Lipschitz constant of $\phi$, the function $V = \sum_k (N_k - z_{1k}) + \eta^T P\eta$ satisfies $\dot V \le -\sum_k z_{2k} + \big(-1/\epsilon + 2\|P\| M \|D(\epsilon)\|\big)\|\eta\|^2 \le 0$ for $\epsilon$ small enough, and LaSalle's invariance principle gives the conclusion.

## Sources

- Candy Sonveaux, Christophe Prieur, Gildas Besançon and Joseph J. Winkin, "Observer-based output feedback for an age-structured SIRD model", arXiv:2410.19481v1 (2024), Section V: the change of variables (23)–(25), the chain-of-integrators form (27)–(29), Remark 1 and Lemma 2 (Lipschitz properties), the high-gain observer (32) and Theorem 3, <https://doi.org/10.48550/arXiv.2410.19481>. Published version: IEEE Transactions on Automatic Control 71 (2026) 583–589, <https://doi.org/10.1109/tac.2025.3600590>.
