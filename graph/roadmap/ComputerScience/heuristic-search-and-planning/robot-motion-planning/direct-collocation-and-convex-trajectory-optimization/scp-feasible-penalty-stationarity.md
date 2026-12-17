# Multiplier correspondence at a feasible point of the ℓ₁-penalized problem

Use the data and stationarity convention of constrained Clarke stationarity for an $\ell_1$ dynamics penalty. Let $x\in\mathcal C$ satisfy $h(x)=0$. Then $x$ is constrained Clarke stationary for $J_\mu$ if and only if there exists $\lambda\in\mathbb R^m$ such that

$$
\max_{1\le i\le m}|\lambda_i|\le\mu,\qquad
-\nabla J_0(x)-Dh(x)^{\mathsf T}\lambda\in N_{\mathcal C}(x),
$$

where $Dh(x)$ is the Jacobian of $h$ and the superscript denotes transpose. If $\mathcal C=\{z\in O:a_j(z)\le0\text{ for }1\le j\le q\}$ for a nonnegative integer $q$ and continuously differentiable functions $a_j:O\to\mathbb R$, the normal-cone condition gives the original mixed-constraint KKT stationarity equation under LICQ: if the gradients of all components of $h$ and of the active inequalities $a_j(x)=0$ are linearly independent, it is equivalent to the existence of $\nu_j\ge0$ with $\nu_j a_j(x)=0$ for $1\le j\le q$ and

$$
\nabla J_0(x)+Dh(x)^{\mathsf T}\lambda+\sum_{j=1}^q\nu_j\nabla a_j(x)=0.
$$

## Depends on

- [Constrained Clarke stationarity for an ℓ₁ dynamics penalty](scp-penalty-clarke-stationarity.md)

## Proof depends on

- [Karush–Kuhn–Tucker conditions with mixed constraints under LICQ](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/karush-kuhn-tucker-mixed.md)

## Sources

- Y. Mao, M. Szmuk, and B. Açıkmeşe, "Successive Convexification of Non-Convex Optimal Control Problems and Its Convergence Properties", Proceedings of the 2016 IEEE 55th Conference on Decision and Control (2016), 3636–3641, doi:10.1109/CDC.2016.7798816, arXiv:1608.05133v3, Section III-A, Lemma 2 and Theorem 2, equations (18)–(20); finite-dimensional ℓ₁ form.
