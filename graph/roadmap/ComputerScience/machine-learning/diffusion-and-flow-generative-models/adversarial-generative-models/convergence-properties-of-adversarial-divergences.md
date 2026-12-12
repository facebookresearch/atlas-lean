# Approximation and convergence properties of adversarial divergences

An adversarial divergence defined as a supremum over critics need not detect differences of distributions; under structural conditions on the critics its minimizers include all moment-matching distributions, and on compact spaces convergence of the objective implies weak convergence to the minimizer set.

**Theorem (minimizers and convergence of adversarial divergences).** Let $\mathcal{X}$ be a topological space and $\mathcal{F} \subseteq C_b(\mathcal{X}^2)$ nonempty. The adversarial divergence of $\mathcal{F}$ is

$$
\tau(\mu \,\|\, \nu) = \sup_{f \in \mathcal{F}} \mathbb{E}_{\mu \otimes \nu} \bigl[ f(x, y) \bigr] \in \mathbb{R} \cup \{+\infty\}, \qquad \mu, \nu \in \mathcal{P}(\mathcal{X}),
$$

and for a target $\mu^*$ the set of minimizers is $\operatorname{opt}_{\tau, \mu^*} = \{ \mu : \tau(\mu^* \| \mu) = \inf_{\mu'} \tau(\mu^* \| \mu') \}$; $\tau$ is strict if $\operatorname{opt}_{\tau, \mu^*} = \{\mu^*\}$ for every $\mu^*$.

1. (Generalized moment matching.) Let $\Theta \subseteq \mathbb{R}^n$, $v_\theta \in C_b(\mathcal{X})$ and $r_\theta \in C_b(\mathcal{X}^2)$, and $\mathcal{F} = \{ m_\theta - r_\theta : \theta \in \Theta \}$ with $m_\theta(x, y) = v_\theta(x) - v_\theta(y)$. Suppose there is $c \in \mathbb{R}$ such that for all $\mu, \nu$, $\inf_\theta \mathbb{E}_{\mu \otimes \nu} r_\theta = c$ and some $\theta_{\mu\nu}$ has $\mathbb{E}_{\mu \otimes \nu} r_{\theta_{\mu\nu}} = c$ and $\mathbb{E}_{\mu \otimes \nu} m_{\theta_{\mu\nu}} \ge 0$. Then $\tau$ is an adversarial divergence and for every $\mu^*$

$$
\operatorname{opt}_{\tau, \mu^*} \supseteq \mathcal{M}_{\mu^*} = \bigl\{ \mu : \mathbb{E}_{\mu} v_\theta = \mathbb{E}_{\mu^*} v_\theta \text{ for all } \theta \in \Theta \bigr\} .
$$

Equality holds under the further differentiability and interiority conditions of the source; for instance, for the linear f-GAN with critics $\theta^\top (\psi, 1)$ built from continuously differentiable $\psi = (\psi_i)_{i \le n}$ on a compact $\mathcal{X}$, $\operatorname{opt}_{\tau, \mu^*} = \{ \mu : \mathbb{E}_\mu \psi = \mathbb{E}_{\mu^*} \psi \}$.
2. (Convergence.) If $\mathcal{X}$ is a compact metric space, then $\operatorname{opt}_{\tau, \mu^*} \ne \emptyset$, and whenever $\tau(\mu^* \| \mu_n) \to \inf_{\mu'} \tau(\mu^* \| \mu')$, the sequence $(\mu_n)$ converges weakly to the set $\operatorname{opt}_{\tau, \mu^*}$. In particular, for strict $\tau$ it converges weakly to $\mu^*$; the objectives of f-GANs, the Wasserstein-1 distance and maximum mean discrepancy with a characteristic kernel are strict on compact metric spaces.

Without the structural conditions in item 1, minimizers need not match moments. On $\mathcal{X} = \{0, 1\}$, the class $\mathcal{F} = \{ 0, (x, y) \mapsto x - y \}$ gives $\tau(\mu \| \nu) = \max\{0, \mathbb{E}_\mu x - \mathbb{E}_\nu y\}$, so $\operatorname{opt}_{\tau, \mu^*} = \{ \mu : \mathbb{E}_\mu x \ge \mathbb{E}_{\mu^*} x \}$, which strictly contains $\mathcal{M}_{\mu^*}$; for instance $\tau(\delta_0 \| \delta_1) = 0$.

## Expansion

Item 1 compares, for $\mu \in \mathcal{M}_{\mu^*}$, each critic $m_\theta - r_\theta$ with the lower bound $-c$, using $\mathbb{E}_{\mu^* \otimes \mu} m_\theta = 0$ on $\mathcal{M}_{\mu^*}$, and shows that $-c$ is the minimal value via $\theta_{\mu\nu}$. Item 2 uses compactness of $\mathcal{P}(\mathcal{X})$ in the weak topology and lower semicontinuity of $\tau(\mu^* \| \cdot)$, a supremum of continuous linear functionals. The two-point example shows that the residual conditions, not the span of the critics alone, produce moment matching. Pages needed: adversarial divergences and their convexity, the moment-matching lemma, weak compactness of probability measures on compact metric spaces, and lower semicontinuity of suprema of continuous functionals.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Liu, O. Bousquet and K. Chaudhuri, *Approximation and convergence properties of generative adversarial learning*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), 2017; numbering of arXiv:1705.08991v1, Definitions 1-3, Theorems 4 and 10 and Corollary 6. <https://arxiv.org/abs/1705.08991v1>
