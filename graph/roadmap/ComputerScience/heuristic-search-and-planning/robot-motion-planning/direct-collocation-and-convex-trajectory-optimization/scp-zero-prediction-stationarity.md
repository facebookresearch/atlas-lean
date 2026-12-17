# Zero predicted reduction implies penalized SCP stationarity

Use the data of constrained Clarke stationarity for an $\ell_1$ dynamics penalty and suppose $\mathcal C$ is compact. Fix a base point $x\in\mathcal C$, a norm $\|\cdot\|$ on $\mathbb R^d$, and a radius $\Delta>0$. Define the trial set $B_{\mathcal C}(x,\Delta)=\{z\in\mathcal C:\|z-x\|\le\Delta\}$ and the model

$$
M_x(z)=J_0(z)+\mu\|h(x)+Dh(x)(z-x)\|_1,
$$

where $Dh(x)$ is the Jacobian of $h$ at $x$. For any minimizer $y$ of $M_x$ over $B_{\mathcal C}(x,\Delta)$, the predicted reduction $P_x(y)=J_\mu(x)-M_x(y)$ is nonnegative. If $P_x(y)=0$, then $x$ is constrained Clarke stationary for $J_\mu$ on $\mathcal C$.

## Depends on

- [Constrained Clarke stationarity for an ℓ₁ dynamics penalty](scp-penalty-clarke-stationarity.md)

## Proof depends on

None.

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, "Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties", Proceedings of the 2016 IEEE 55th Conference on Decision and Control (2016), 3636–3641, doi:10.1109/CDC.2016.7798816, arXiv:1608.05133v3, Section II-B, equations (5), (6), and (9), and Section III-B, Theorem 3 and its proof; finite-dimensional ℓ₁ form with a radius on the full displacement.
