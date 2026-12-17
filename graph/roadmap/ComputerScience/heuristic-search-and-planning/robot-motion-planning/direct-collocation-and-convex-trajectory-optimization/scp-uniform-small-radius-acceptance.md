# Uniform small-radius acceptance near a nonstationary SCP point

Use the data of constrained Clarke stationarity for an $\ell_1$ dynamics penalty and suppose $\mathcal C$ is compact. Fix a norm $\|\cdot\|$ on $\mathbb R^d$. For $x\in\mathcal C$ and $\Delta>0$, define $B_{\mathcal C}(x,\Delta)=\{z\in\mathcal C:\|z-x\|\le\Delta\}$. For $z\in\mathcal C$, define the model and predicted reduction by

$$
M_x(z)=J_0(z)+\mu\|h(x)+Dh(x)(z-x)\|_1,\qquad P_x(z)=J_\mu(x)-M_x(z),
$$

where $Dh(x)$ is the Jacobian of $h$ at $x$. Let $\bar x\in\mathcal C$ be nonstationary in the constrained Clarke sense, and fix $0<c<1$. There exist $\varepsilon>0$, $\bar\Delta>0$, and $a>0$ such that for every $x\in\mathcal C$ with $\|x-\bar x\|<\varepsilon$, every $0<\Delta\le\bar\Delta$, and every minimizer $y$ of $M_x$ over $B_{\mathcal C}(x,\Delta)$,

$$
P_x(y)\ge a\Delta,\qquad
\frac{J_\mu(x)-J_\mu(y)}{P_x(y)}\ge c.
$$

## Depends on

- [Constrained Clarke stationarity for an ℓ₁ dynamics penalty](scp-penalty-clarke-stationarity.md)

## Proof depends on

- [Zero predicted reduction implies penalized SCP stationarity](scp-zero-prediction-stationarity.md)

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, "Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties", Proceedings of the 2016 IEEE 55th Conference on Decision and Control (2016), 3636–3641, doi:10.1109/CDC.2016.7798816, arXiv:1608.05133v3, Section III-B, equation (21), Lemma 3 and its proof through the estimate following (28), and the feasible comparison in the proof of Theorem 4, equations (32)–(36); finite-dimensional full-displacement form and threshold range from the proof.
