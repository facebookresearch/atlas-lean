# Similarity-transformation criterion for global structural identifiability

**Setting.** Consider the analytic input-affine model

$$\dot x = f(x,\theta) + \sum_{i=1}^m g_i(x,\theta)u_i,\qquad y = h(x,\theta),\qquad x(0) = x_0(\theta),$$

on an open set of $\mathbb{R}^n$, with parameter $\theta \in \Theta$. The admissible inputs are all bounded measurable functions $u:[0,\infty)\to\mathbb{R}^m$. Two parameter values $\theta, \theta'$ have the same input–output map if, for every admissible input, the outputs $y(t;\theta)$ and $y(t;\theta')$ coincide on the common interval on which both solutions exist; the model is *globally structurally identifiable* at $\theta$ if every $\theta'$ with the same input–output map as $\theta$ equals $\theta$. The model is *locally reduced* at $x_0(\theta)$ if it satisfies the controllability (accessibility) rank condition and the observability rank condition there.

**Criterion (local state isomorphism).** Let the model be locally reduced at $x_0(\theta)$, and consider the parameter values $\theta'$ at which it is locally reduced at $x_0(\theta')$. Call $\theta'$ *conjugate* to $\theta$ if there exist an open neighbourhood $V$ of $x_0(\theta)$ and an analytic map $\lambda: V \to \mathbb{R}^n$, both allowed to depend on $\theta'$, with $\operatorname{rank}\,\partial\lambda/\partial x = n$ on $V$ and

$$\lambda(x_0(\theta)) = x_0(\theta'),\qquad f(\lambda(x),\theta') = \frac{\partial\lambda}{\partial x}(x)\,f(x,\theta),$$

$$g_i(\lambda(x),\theta') = \frac{\partial\lambda}{\partial x}(x)\,g_i(x,\theta)\ (i = 1,\dots,m),\qquad h(\lambda(x),\theta') = h(x,\theta)\quad (x \in V).$$

If every such $\theta'$ conjugate to $\theta$ equals $\theta$, the model is globally structurally identifiable at $\theta$ (among these parameter values). Conversely, if some $\theta' \ne \theta$ is conjugate to $\theta$, then for every admissible input the outputs at $\theta$ and $\theta'$ agree on an initial time interval.

The page differs from the source's Theorem 1 in three places. First, Theorem 1 itself names no input class; the source states just before it the standing assumption "that the entire class of bounded and measurable functions is available for stimulus", and the page builds that assumption into the definition of the input–output map. With a smaller input class the criterion fails: for $\dot x = \theta u$, $x(0) = 0$, $y = x$ with only $u \equiv 0$ admissible, every $\theta$ gives the same output, although no $\theta' \ne \theta$ is conjugate to $\theta$. Second, the source fixes "an open neighbourhood" $V$ of the initial state before quantifying over the competing parameters, while a local state isomorphism need only exist near the initial point, on a neighbourhood that may depend on $\theta'$. With a fixed $V$ the test can wrongly certify identifiability: for $x \in \mathbb{R}$, $x(0) = 0$, zero drift, input field $g_p(x) = (1-p)\cos^2 x + p$ and output $h_p(x) = \big((1-p)x + p\arctan x,\ p(p-1)\big)$, the values $p = 0$ and $p = 1$ give the same output $(\arctan U, 0)$ for every input with integral $U$, yet on $V = \mathbb{R}$ only the identity conjugates $p = 0$ to an admissible $p'$, since the conjugating map $\tan x$ exists only near $0$. The page therefore quantifies over the germ $(V, \lambda)$. Third, Theorem 1 is an equivalence: "Then (1) is globally identifiable at θ if and only if conditions (10)–(14) imply θ′ = θ", so its "only if" half says that a conjugate $\theta' \ne \theta$ makes the model not globally identifiable at $\theta$, that is, that $\theta$ and $\theta'$ have the same input–output map. The page states only the weaker converse that the outputs agree on an initial time interval for every admissible input. A conjugating germ maps trajectories onto trajectories only while they stay in $V$, and the page's definition of the same input–output map asks for equal outputs on the whole common interval of existence; the source gives no argument that agreement extends beyond the time the trajectories spend in $V$, so the page does not claim the necessity half of Theorem 1.

## Depends on

- [Taylor-series identifiability test](taylor-series-identifiability-test.md)
- [Generating-series identifiability test](generating-series-identifiability-test.md)
- [Identifiability-tableau rank test](identifiability-tableau-rank-test.md)

## Expansion

By the local state isomorphism theorem, for the full class of bounded measurable inputs two locally reduced analytic systems produce the same input–output behaviour near the initial time exactly when their vector fields, output maps and initial states are related by a local diffeomorphism $\lambda$ defined on some neighbourhood of the initial state. Equal input–output maps give equal behaviour near the initial time, hence a conjugating germ, which gives the first direction; a conjugating germ maps trajectories onto trajectories while they stay in $V$, which gives the converse. Identifiability is then the statement that the only parameter value admitting such an isomorphism with the model at $\theta$ is $\theta$ itself. In practice the conjugacy conditions form a system of first-order linear inhomogeneous partial differential equations for $\lambda$; when the observability rank condition holds, $\lambda$ can be shown to be linear in some formulations, which reduces the test to algebra, but checking the rank conditions and solving the PDE system becomes costly for large nonlinear models.

## Sources

- Chis OT, Banga JR, Balsa-Canto E, "Structural identifiability of systems biology models: a critical comparison of methods", PLoS One (2011), Methods: "Similarity transformation approach" (the standing assumption on inputs), Theorem 1 and conditions (10)–(14), <https://doi.org/10.1371/journal.pone.0027755>, PMCID PMC3222653.
