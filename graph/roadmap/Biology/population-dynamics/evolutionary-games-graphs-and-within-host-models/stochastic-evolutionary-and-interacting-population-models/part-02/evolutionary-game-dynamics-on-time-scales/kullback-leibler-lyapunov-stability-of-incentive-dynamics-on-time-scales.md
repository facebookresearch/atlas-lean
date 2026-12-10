# Kullback–Leibler Lyapunov stability of incentive dynamics on time scales

**Incentive dynamics.** On the simplex $\Delta_n$, a game or evolutionary dynamic is described by an **incentive** $\varphi : \Delta_n \to \mathbb R^n$ through

$$x_i^{\Delta} = \varphi_i(x) - x_i\sum_{j=1}^n\varphi_j(x), \qquad i = 1,\dots,n,$$

where $x^\Delta$ is the time-scale (delta) derivative. On $\mathbb T = \mathbb R$ it is $\dot x$, and on $\mathbb T = h\mathbb Z$, $0 < h \le 1$, it is $(x(t+h) - x(t))/h$. Examples: the replicator incentive $\varphi_i = x_i(f_i(x) - \bar f(x))$, the best-reply incentive $\varphi_i = BR_i(x) - x_i$, and the logit incentive. For instance, $\varphi_i = x_if_i(x)/\bar f(x)$ with $\bar f = \sum_j x_jf_j > 0$ gives the continuous replicator equation (up to velocity) when $h \to 0$ and the discrete replicator map $x_i' = x_if_i(x)/\bar f(x)$ when $h = 1$.

An interior state $\hat x$ is an **incentive stable state (ISS)** if, for all $x \ne \hat x$ in a neighbourhood of $\hat x$,

$$\sum_i\frac{\hat x_i\,\varphi_i(x)}{x_i} > \sum_i\varphi_i(x).$$

For the replicator incentive this is exactly the evolutionarily stable state (ESS) condition $\hat x\cdot f(x) > x\cdot f(x)$.

**Theorem.**

1. (Lyapunov function in continuous time.) For $\mathbb T = \mathbb R$, the Kullback–Leibler divergence $D(x) = \sum_i\hat x_i\log(\hat x_i/x_i)$ is a local Lyapunov function for the incentive dynamic if and only if $\hat x$ is an ISS. Hence an interior ISS is locally asymptotically stable in continuous time.

   The source (arXiv:1210.5539v4, Theorems 1, 4 and 6) states this for every $\mathbb T = h\mathbb Z$ with $0 \le h \le 1$, concluding stability "in both continuous and discrete time"; its Lemma 1 inequality is exact only at $h = 0$, and the discrete claim is false for every $h > 0$. Counterexample: replicator incentive, $n = 2$, $f(x) = A'x$ with $A' = \begin{pmatrix}0&6\\6&0\end{pmatrix}$, $\hat x = (\tfrac12,\tfrac12)$, $h = 1$. The ISS condition holds ($3(1-2p)^2 > 0$), but with $q = p - \tfrac12$ the map is $q' = -2q + 12q^3$, so $\hat x$ is unstable and $D$ grows from $0.000200$ to $0.000800$ in one step ($p = 0.51 \to 0.480012$); scaling the payoff matrix by $k > 4/h$ breaks every $h \in (0,1]$. The page therefore restricts items 1 and 3 to $\mathbb T = \mathbb R$.
2. (ESS and payoff-positive dynamics.) Assume linear fitness, $f(x) = Ax$, and call an incentive **payoff positive** if $\varphi_i(x)/x_i - \sum_j\varphi_j(x) > 0 \iff f_i(x) > x\cdot f(x)$ for every $i$. Then an interior ESS is asymptotically stable for every smooth payoff-positive dynamic that has a nontrivial linearization at it (the source's Theorem 2, after Cressman; the source states that its results from this point on assume linear fitness). The source first normalizes the incentive and then states the condition without the sum: "Without loss of generality, we assume Σi ϕi(x) = 0 for every x ∈ ∆. ... the payoff positivity requirement, ϕi(x)/xi > 0 ⇔ fi(x) > x · f(x)". This page writes the condition for the normalized incentive $\varphi_i - x_i\sum_j\varphi_j$, which defines the same dynamic, so that it applies to every incentive; the unnormalized condition $\varphi_i(x)/x_i > 0 \iff f_i(x) > x\cdot f(x)$ would admit dynamics the source's theorem does not cover.
3. (Geometric generalization.) If the KL divergence is replaced by the divergence $D_G$ of a Riemannian metric $G$ on the simplex whose components have reciprocals that are escort functions (for example the Shahshahani metric), then, for $\mathbb T = \mathbb R$, $D_G$ is again a local Lyapunov function for the corresponding adaptive dynamics at an ESS. For several populations in continuous time, each with its own metric, $\sum_\alpha D_{G_\alpha}(\hat x_\alpha\|x_\alpha)$ is a local Lyapunov function if and only if $\sum_\alpha\varphi_\alpha(x_\alpha)\cdot G_\alpha(x_\alpha)(\hat x_\alpha - x_\alpha) > 0$ near $\hat x$.

So in continuous time the ESS stability theorem of replicator dynamics extends to incentive dynamics and to a family of information geometries; the source's extension to discrete time scales $h\mathbb Z$, $h > 0$, fails (item 1).

## Expansion

On $\mathbb T = \mathbb R$, with $\Phi = \sum_j\varphi_j$, the classical computation gives $\dot D = -\bigl(\sum_i\hat x_i\varphi_i/x_i - \Phi\bigr)$, which is negative near $\hat x$ exactly under the ISS inequality. Escort and metric versions replace $\log$ by the escort logarithm $\int_1^x dv/e(v)$, and the same computation goes through. For $h > 0$, $x_i' = x_i + h(\varphi_i - x_i\Phi)$, so $D(x') - D(x) = -\sum_i\hat x_i\log\bigl(1 + h(\varphi_i/x_i - \Phi)\bigr)$; since $-\log(1+y) \ge -y$, this is only bounded below by $-h\bigl(\sum_i\hat x_i\varphi_i/x_i - \Phi\bigr)$, so the ISS inequality does not make it negative, as the counterexample in item 1 shows.

## Sources

- Marc Harper, Dashiell E. A. Fryer, "Stability of Evolutionary Dynamics on Time Scales", arXiv (2012). Section 2 (incentive dynamics and ISS), Section 3 (Theorem 1), Section 4 (Theorem 2), Sections 6–8 (Theorems 3–6). <https://doi.org/10.48550/arXiv.1210.5539>. Published version: "Lyapunov Functions for Time-Scale Dynamics on Riemannian Geometries of the Simplex", Dynamic Games and Applications 5(3) (2015), 318–333, <https://doi.org/10.1007/s13235-014-0124-0>; locators above refer to the arXiv version.
