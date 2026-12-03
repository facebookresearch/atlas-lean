# Systemic risk measures with scenario-dependent allocations

Let $(\Omega, \mathcal{F}, P)$ be a probability space and $N$ the number of institutions. For $n = 1, \dots, N$ let $u_n : \mathbb{R} \to \mathbb{R}$ be increasing, strictly concave and differentiable, with $u_n'(-\infty) = \infty$ and $u_n'(\infty) = 0$, and with $u_n(x)/x \to \infty$ as $x \to -\infty$. Let $\varphi_n(x) = -u_n(-|x|) + u_n(0)$. It is a *strict Young function*: finite, even and convex with $\varphi_n(0) = 0$ and $\varphi_n(x)/x \to \infty$ as $x \to \infty$. Indeed $t \mapsto -u_n(-t)$ is convex and non-decreasing because $u_n$ is concave and increasing, so its composition with the convex function $|x|$ is convex, and $\varphi_n(x)/x = (u_n(0) - u_n(-x))/x \to \infty$ because $u_n(s)/s \to \infty$ as $s \to -\infty$. For a strict Young function $\varphi$ the *Orlicz heart* is

$$
M^\varphi = \{ X \in L^0(\mathbb{R}) : E[\varphi(cX)] < \infty \text{ for all } c > 0 \} ;
$$

let $M^\Phi = M^{\varphi_1} \times \dots \times M^{\varphi_N}$. Let $\mathcal{C}_{\mathbb{R}} = \{ Y : \sum_n Y_n \in \mathbb{R} \}$ be the random allocations whose total is deterministic, and let $\mathcal{C}_0 \subseteq \mathcal{C}_{\mathbb{R}}$ be a set of random vectors in $L^0(\mathbb{R}^N)$, the admissible allocations, such that $\mathcal{C} = \mathcal{C}_0 \cap M^\Phi$ is a convex cone with $\mathbb{R}^N \subseteq \mathcal{C} \subseteq \mathcal{C}_{\mathbb{R}}$. Assume $\sum_n u_n(M_n) \ge B$ for some $M \in \mathbb{R}^N$, and that, with $v_n(y) = \sup_x (u_n(x) - xy)$, for every probability $Q \ll P$, $E[v_n(dQ/dP)] < \infty$ holds if and only if $E[v_n(\lambda \, dQ/dP)] < \infty$ for all $\lambda > 0$. The *systemic risk measure* is

$$
\rho(X) = \inf\Big\{ \sum_{n=1}^N Y_n : Y \in \mathcal{C},\ E\Big[ \sum_{n=1}^N u_n(X_n + Y_n) \Big] \ge B \Big\}, \qquad X \in M^\Phi :
$$

the least total cash, fixed today, that secures the system when its split among the institutions may depend on the scenario.

With $\mathcal{C} = \mathbb{R}^N$ the allocation is deterministic, and with $\mathcal{C} = \mathcal{C}_{\mathbb{R}} \cap M^\Phi$ the regulator may redistribute cash freely across scenarios. It is the [acceptance-set construction](systemic-risk-measures-via-acceptance-sets.md) with cost $\pi(Y) = \sum_n Y_n$ and acceptance sets $\mathcal{A}^Y = \{ Z : E[\sum_n u_n(Z_n + Y_n)] \ge B \}$.

## Depends on

- [Systemic risk measures via acceptance sets](systemic-risk-measures-via-acceptance-sets.md): the acceptance-set construction of which this is a case.

## Proof depends on

- The only claim, that each $\varphi_n$ is a strict Young function, is verified on the page from the concavity, monotonicity and growth of $u_n$; the closing remark identifies the cost and acceptance sets directly from the definitions.

## Sources

- F. Biagini, J.-P. Fouque, M. Frittelli and T. Meyer-Brandis, “On fairness of systemic risk measures”, *Finance and Stochastics* 24(2) (2020), 513–564, <https://doi.org/10.1007/s00780-020-00417-4>; open-access version of record: <https://link.springer.com/content/pdf/10.1007/s00780-020-00417-4.pdf>: Section 1 (definitions (1.5), (1.7), Definitions 1.1 and 1.2), Section 2 (Orlicz setting, (2.3), Assumption 2.2, Proposition 2.4, Definition 2.5), Section 3 (Proposition 3.1 with (3.2)–(3.3)) and Section 4.1 (Proposition 4.1).
