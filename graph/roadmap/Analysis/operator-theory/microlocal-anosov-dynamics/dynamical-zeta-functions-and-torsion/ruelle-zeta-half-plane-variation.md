# First variation of twisted Ruelle zeta in the convergence half-plane

Let $M$ be a closed connected oriented smooth manifold, let $(X_\tau)_{|\tau|<a}$ be a smooth family of smooth Anosov vector fields with $a>0$, and fix a representation $\rho:\pi_1(M)\to\operatorname{GL}_r(\mathbb C)$ with $r\ge 1$. Denote the flow of $X_\tau$ by $\varphi_t^\tau$. Define $q_\tau$ by projecting $\partial_\tau X_\tau$ onto the flow line in the invariant splitting $TM=\mathbb RX_\tau\oplus E_s(X_\tau)\oplus E_u(X_\tau)$: the projection is $q_\tau X_\tau$. Here $E_s$ and $E_u$ contract exponentially in forward and backward time, respectively.

There are $0<b<a$ and $C>0$ such that on $\Omega=\{s\in\mathbb C:\operatorname{Re}s>C\}$ the twisted Ruelle zeta function, taken in the convention $\zeta_{X_\tau,\rho}(s)=\prod_{\gamma\,\mathrm{primitive}}\det(I_r-\varepsilon_\gamma\rho([\gamma])e^{-s\ell(\gamma)})$ over primitive closed trajectories of $X_\tau$, is nonzero, depends $C^1$ on $\tau\in(-b,b)$ in the compact-open topology on holomorphic functions, and satisfies

$$
\frac{\partial_\tau\zeta_{X_\tau,\rho}(s)}{\zeta_{X_\tau,\rho}(s)}=-s\sum_{\gamma}\frac{\ell^\sharp(\gamma)}{\ell(\gamma)}\,e^{-s\ell(\gamma)}\varepsilon_\gamma\operatorname{tr}\bigl(\rho([\gamma])\bigr)\int_0^{\ell(\gamma)}q_\tau\bigl(\varphi_t^\tau(x_\gamma)\bigr)\,dt.
$$

For a fixed $\tau$, the sum is over the closed trajectories of $X_\tau$ modulo time translation, including all positive iterates. The period of the traversal is $\ell(\gamma)$, the least positive period of its underlying primitive orbit is $\ell^\sharp(\gamma)$, and $x_\gamma$ is any point on the trajectory. A traversal is primitive if $\ell(\gamma)=\ell^\sharp(\gamma)$. The sign $\varepsilon_\gamma$ is $+1$ if the pullback of the unstable bundle along that traversal is orientable and $-1$ otherwise. The class $[\gamma]$ is the conjugacy class in $\pi_1(M)$ of the oriented traversal, so the determinant and trace are independent of a representative. Here $I_r$ is the identity matrix of size $r$.

## Depends on

- [Ruelle dynamical zeta function](ruelle-dynamical-zeta-function.md)

## Proof depends on

- [First variation of primitive periods of Anosov flows](anosov-primitive-period-variation.md)

## Sources

- N. V. Dang, C. Guillarmou, G. Rivière, and S. Shen, The Fried conjecture in small dimensions, Invent. Math. 220 (2020), no. 2, 525–579, doi:10.1007/s00222-019-00935-9, arXiv:1807.01189v3, Section 4, equations (4.1)–(4.2); Section 4.1, Remark 4; and Section 4.2, Lemma 4.3 and its proof, pp. 13–14 in the arXiv version.
