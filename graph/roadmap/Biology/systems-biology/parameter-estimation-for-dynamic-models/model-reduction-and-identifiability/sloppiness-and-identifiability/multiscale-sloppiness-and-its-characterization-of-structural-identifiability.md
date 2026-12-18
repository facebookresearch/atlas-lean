# Multiscale sloppiness and its characterization of structural identifiability

A model $M$ with parameter space $P\subseteq\mathbb R^r$ has a *model prediction map* $\phi:P\to\mathbb R^N$ giving the noise-free data at each parameter. Parameters are equivalent, $p\sim_{M,\phi}p'$, when $\phi(p)=\phi(p')$. The model is globally identifiable if $\phi$ is injective, generically identifiable if $\phi$ is generically injective, and locally identifiable if almost all nonempty fibres of $\phi$ have no accumulation points. It is rationally identifiable if each parameter is a rational function of the $\phi_i$, that is $\mathbb R(p_1,\dots,p_r)=\mathbb R(\phi_1,\dots,\phi_N)$.

A noise model $\psi$ for the observed data induces a premetric $d$ on $P$ through the Kullback–Leibler divergence between the data distributions at two parameters. The model is *sloppy* at $p_0$ when $d$ departs strongly from a chosen reference metric $d_P$ near $p_0$. The classical version, *infinitesimal sloppiness*, is the condition number of the Fisher information matrix at $p_0$. The *$\delta$-sloppiness* at $p_0$ is

$$
\mathcal S_{p_0}(\delta)=\frac{\sup\{d(p,p_0):d_P(p,p_0)=\delta\}}{\inf\{d(p,p_0):d_P(p,p_0)=\delta\}}.
$$

**Theorem.** Suppose $P$ is closed in $\mathbb R^r$, $d_P$ is strongly equivalent to the Euclidean metric (so every $d_P$-sphere in $P$ is compact), and $p\mapsto d(p,p_0)$ is lower semicontinuous on $P$, and the noise model separates predictions ($d(p,p_0)=0$ only if $\phi(p)=\phi(p_0)$). The source does not state this separation as a hypothesis: it derives it from the noise model depending on $p$ only through $\phi(p)$, which gives only the converse implication. The last two conditions hold, for example, when $\phi$ is continuous and the noise is additive Gaussian $\mathcal N(\phi(p),\Sigma)$ with $\Sigma$ positive definite, since then $d(p,p_0)=\tfrac K2\langle\phi(p)-\phi(p_0),\Sigma^{-1}(\phi(p)-\phi(p_0))\rangle$ with $K$ the number of replicates. Then the equivalence class of $p_0$ is a single point if and only if

$$
\inf_{p\in P}\{d(p,p_0):d_P(p,p_0)=\delta\}>0\qquad\text{for all }\delta>0.
$$

In other words, a positive denominator of $\mathcal S_{p_0}(\delta)$ at every scale is equivalent to structural identifiability at $p_0$; the source likewise ties identifiability to "the denominator of $\mathcal S_{p_0}(\delta)$". Finiteness of $\mathcal S_{p_0}(\delta)$ itself is not equivalent, because the numerator can be infinite at an identifiable point: take $P=\mathbb R^2$, $d_P$ Euclidean, $p_0=0$, noise $\mathcal N(\phi(p),I)$ with one replicate, $p^*=(1,0)$ and $\phi(p)=(p,g(p))$ with $g(p)=1/|p-p^*|$ for $p\neq p^*$ and $g(p^*)=0$. Then $\phi$ is injective, $d(p,0)=\tfrac12\big(|p|^2+(g(p)-1)^2\big)$ is lower semicontinuous and at least $\tfrac12$ on the unit circle, but it is unbounded there, so $\mathcal S_0(1)=+\infty$. The "if" direction (a positive infimum at every scale forces $[p_0]=\{p_0\}$) needs none of the three assumptions.

The source's Theorem 4.13 prints: "Let $(M,\phi,\psi,d_P)$ be a mathematical model \dots\ and a choice of reference metric $d_P$, which we assume is strongly equivalent to the Euclidean metric. The equivalence class $[p_0]$ of the parameter $p_0$ has size one if and only if $\inf_{p\in P}\{d(p,p_0)\mid d_P(p,p_0)=\delta\}>0$ for all $\delta>0$." Its proof of the "only if" direction assumes that this infimum is attained. This page adds closedness of $P$ and lower semicontinuity of $d(\cdot,p_0)$ because without either the "only if" direction is false. For closedness, see the example in the proof sketch. For lower semicontinuity, take $P=\mathbb R^2$ (closed), $d_P$ Euclidean, $p_0=0$, noise $\mathcal N(\phi(p),I)$ with one replicate, $\phi(\cos t,\sin t)=(0,0,t)$ for $t\in(0,2\pi]$ and $\phi(x,y)=(x,y,0)$ off the unit circle. Then $\phi$ is injective, so $[p_0]=\{p_0\}$, but along the unit circle $d(p_t,p_0)=t^2/2\to 0$ as $t\to 0^+$, so the infimum at $\delta=1$ is $0$.

**Linear Gaussian case.** For additive Gaussian noise $\mathcal N(\phi(p),\Sigma)$ and linear $\phi$, the Fisher-information approximation is exact: $d_{\mathrm{FIM},p_0}=d$ for every $p_0$. If $\phi$ and $\psi$ are real-analytic and maximum likelihood estimates exist for generic data, then for almost all data the set of maximum likelihood estimates is exactly one $\sim_{M,\phi}$ equivalence class.

## Proof sketch

If $p\neq p_0$ has the same predictions, then $d(p,p_0)=0$ at scale $\delta=d_P(p,p_0)$, so the infimum vanishes. Conversely, a zero infimum at some scale is attained, because a lower semicontinuous function attains its infimum on the compact $d_P$-sphere; this gives a distinct parameter with identical data distribution, hence identical predictions. Closedness of $P$ is needed for that compactness: on the open half-plane $P = \{x > 0\} \subset \mathbb R^2$ with $p_0 = (1,0)$, the map $\phi(x,y) = \big(1 - x(1-x),\ x(x-1)(x-\tfrac12),\ xy\big)$ is injective, yet $\phi(p) \to \phi(p_0)$ as $p \to (0,\sqrt3)$ along the circle $|p - p_0| = 2$, so the infimum at $\delta = 2$ is $0$. For linear Gaussian models the KL divergence is exactly the quadratic form $\tfrac12(p-p_0)^\top J^\top\Sigma^{-1}J(p-p_0)$, which is the Fisher metric. These notions apply to the ODE models of systems biology, where $\phi$ maps rate constants to observed trajectories.

## Sources

- Emilie Dufresne, Heather A. Harrington and Dhruva V. Raman, "The geometry of Sloppiness", *Journal of Algebraic Statistics* 9 (2018), 30–68, <https://doi.org/10.18409/jas.v9i1.64>. Preprint version: arXiv:1608.05679 (2016), Definitions 2.8, 3.1, 3.7, 4.2, 4.5, 4.11, Propositions 3.4, 4.9, 4.15 and Theorem 4.13, <https://doi.org/10.48550/arXiv.1608.05679>.
