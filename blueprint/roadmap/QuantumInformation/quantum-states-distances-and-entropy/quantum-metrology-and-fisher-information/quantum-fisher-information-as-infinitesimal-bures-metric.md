# Quantum Fisher information as the infinitesimal Bures metric

For a smooth constant-rank family of density operators $\rho_\theta$, the squared Bures distance $d_B^2(\rho_\theta, \rho_{\theta+\delta\theta}) = 2(1 - F(\rho_\theta, \rho_{\theta+\delta\theta}))$ expands as $\frac{1}{4} F_Q(\rho_\theta)(\delta\theta)^2 + o((\delta\theta)^2)$, identifying $\frac{1}{4} F_Q$ with the Bures metric.

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space of positive dimension, and let $\theta \mapsto \rho_\theta$ be a $C^2$ family of density operators on an open interval $I \subseteq \mathbb{R}$ whose rank is locally constant at $\theta_0 \in I$. Define the *Bures distance* between two density operators $\rho, \sigma$ by

$$
d_B(\rho, \sigma) = \sqrt{2\bigl(1 - F(\rho, \sigma)\bigr)}, \qquad F(\rho, \sigma) = \operatorname{Tr}\!\sqrt{\sqrt{\rho}\,\sigma\,\sqrt{\rho}},
$$

where $F(\rho, \sigma) \in [0, 1]$ is the root fidelity.

(Braunstein–Caves 1994; Sommers–Życzkowski 2003; Šafránek 2017) As $\delta\theta \to 0$,

$$
F(\rho_{\theta_0}, \rho_{\theta_0 + \delta\theta}) = 1 - \frac{1}{8}\, F_Q(\rho_{\theta_0})\, (\delta\theta)^2 + o\bigl((\delta\theta)^2\bigr),
$$

equivalently

$$
d_B^2(\rho_{\theta_0}, \rho_{\theta_0 + \delta\theta}) = \frac{1}{4}\, F_Q(\rho_{\theta_0})\, (\delta\theta)^2 + o\bigl((\delta\theta)^2\bigr).
$$

The locally constant-rank hypothesis is essential: at points where an eigenvalue vanishes to second order, the Bures metric can jump discontinuously relative to the SLD spectral sum (Šafránek 2017).

## Proof sketch

Let $P$ be the orthogonal projector onto $\operatorname{supp}(\rho_{\theta_0})$ and $Q = I - P$. Because the rank is locally constant near $\theta_0$, there is a smooth unitary family $U(\theta)$ with $U(\theta_0) = I$ and $U(\theta)\operatorname{supp}(\rho_{\theta_0}) = \operatorname{supp}(\rho_\theta)$, whence differentiating $Q U(\theta) \rho_{\theta_0} U(\theta)^\dagger Q$ (or differentiating the identity $Q \rho_\theta Q \ge 0$ along $\rho_\theta = P_\theta \rho_\theta P_\theta$) gives $Q \dot{\rho} Q = 0$ and $\operatorname{Tr}(Q \ddot{\rho} Q) = 2\operatorname{Tr}(Q \dot{\rho} P \rho_{\theta_0}^{-1} P \dot{\rho} Q)$, so $\operatorname{Tr}(P \ddot{\rho} P) = -\operatorname{Tr}(Q \ddot{\rho} Q) = -2\sum_{\lambda_j > 0,\, \lambda_k = 0} \frac{|\langle \psi_j | \dot{\rho} | \psi_k \rangle|^2}{\lambda_j}$. Expanding the matrix square root of $M(\delta\theta) = \sqrt{\rho_{\theta_0}}\,\rho_{\theta_0 + \delta\theta}\,\sqrt{\rho_{\theta_0}}$ on $\operatorname{supp}(\rho_{\theta_0})$ yields

$$
\operatorname{Tr}\!\sqrt{M(\delta\theta)} = 1 + \frac{\delta\theta}{2}\operatorname{Tr}(P\dot{\rho}P) + \frac{(\delta\theta)^2}{4}\left(\operatorname{Tr}(P\ddot{\rho}P) - \sum_{\lambda_j, \lambda_k > 0} \frac{|\langle \psi_j | \dot{\rho} | \psi_k \rangle|^2}{\lambda_j + \lambda_k}\right) + o\bigl((\delta\theta)^2\bigr).
$$

Substituting $\operatorname{Tr}(P\dot{\rho}P) = \operatorname{Tr}(\dot{\rho}) = 0$ and the expression for $\operatorname{Tr}(P\ddot{\rho}P)$ combines the support–support and support–kernel sums into $-\frac{1}{4}\sum_{\lambda_j + \lambda_k > 0} \frac{|\langle \psi_j | \dot{\rho} | \psi_k \rangle|^2}{\lambda_j + \lambda_k} = -\frac{1}{8} F_Q(\rho_{\theta_0})$, proving the expansion for every constant-rank family (including pure states).

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Fidelity of positive semidefinite matrices](../density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Fidelity of positive semidefinite matrices](../density-matrices-and-fidelity/root-fidelity.md)
- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (15)–(18). <https://doi.org/10.1103/PhysRevLett.72.3439>
- H.-J. Sommers and K. Życzkowski, *Bures volume of the set of mixed quantum states*, J. Phys. A: Math. Gen. 36 (2003), 10083–10100, Section 2. <https://doi.org/10.1088/0305-4470/36/39/308>
- D. Šafránek, *Discontinuities of the quantum Fisher information and the Bures metric*, Phys. Rev. A 95 (2017), 052320, Section III. <https://doi.org/10.1103/PhysRevA.95.052320>
