# The orthogonalized dynamic contracting model

**Environment.** Time runs over periods $t = 0, 1, \dots, T$ with $T < \infty$. In period $t$ the agent privately learns a type

$$
\theta_t \in \Theta_t = [\underline\theta_t, \overline\theta_t] \subset \mathbb{R},
$$

takes a hidden action $a_t \in A_t$, where $A_t$ is an open interval of $\mathbb{R}$, then a contractible signal $s_t \in S_t \subseteq \mathbb{R}$ is drawn, and then a contractible decision $x_t \in X_t \subseteq \mathbb{R}^n$ is made. Histories are written with superscripts, $x^t = (x_0, \dots, x_t)$, with $x^{-1}$ empty.

- Given the history, $\theta_t$ has c.d.f. $G_t(\cdot \mid \theta^{t-1}, a^{t-1}, x^{t-1})$ on $\Theta_t$; $G_t$ is continuously differentiable in all of its arguments, and its density $g_t$ in $\theta_t$ is positive on $\Theta_t$.
- The signal $s_t$ has a continuous c.d.f. that depends on $(\theta_t, a_t)$ only through $f_t(\theta_t, a_t)$, for a continuously differentiable $f_t : \Theta_t \times A_t \to \mathbb{R}$.
- The agent's payoff is $\tilde u(\theta^T, a^T, s^T, x^T) - p$, where $p \in \mathbb{R}$ is her payment to the principal and $\tilde u$ is continuously differentiable in each $\theta_t$ and each $a_t$.

**Orthogonalized types.** Let

$$
\varepsilon_t = G_t(\theta_t \mid \theta^{t-1}, a^{t-1}, x^{t-1}) \in E_t = [0, 1].
$$

Because each $G_t(\cdot \mid \cdot)$ is continuous and strictly increasing on $\Theta_t$, there are maps $\psi_t$ with $\theta_t = \psi_t(\varepsilon^t, a^{t-1}, x^{t-1})$; write $\psi^T$ for the whole profile. Given any history, $\varepsilon_t$ is uniformly distributed on $[0,1]$, so $\varepsilon_0, \dots, \varepsilon_T$ are independent. The agent's gross payoff in orthogonalized terms is

$$
u(\varepsilon^T, a^T, s^T, x^T) = \tilde u\big(\psi^T(\varepsilon^T, a^{T-1}, x^{T-1}), a^T, s^T, x^T\big).
$$

**Direct mechanisms.** A *direct mechanism* $(x^T, a^T, p)$ consists of decision rules $x_t : E^t \times S^t \to X_t$, recommended actions $a_t : E^t \times S^{t-1} \to A_t$, and a payment rule $p : E^T \times S^T \to \mathbb{R}$. In each period the agent reports $\hat\varepsilon_t \in E_t$ and chooses an action, both as functions of everything she has observed. The mechanism is *incentive compatible* if reporting truthfully and taking the recommended action maximizes the agent's expected payoff $\mathbb{E}[u - p]$ among all such strategies, for every initial type $\varepsilon_0$. A decision–action rule $(x^T, a^T)$ is *implementable* if some payment rule makes $(x^T, a^T, p)$ incentive compatible.

In the *benchmark case* the principal also observes $\varepsilon_1, \dots, \varepsilon_T$, so the agent reports only $\varepsilon_0$; incentive compatibility and implementability are defined in the same way with that restricted strategy set.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: a definition has no proof.

## Sources

- P. Eső and B. Szentes, "Dynamic contracting: An irrelevance theorem", *Theoretical Economics* 12(1) (2017), 109–139, <https://doi.org/10.3982/te2127>: Section 2 (Environment; Orthogonalization of information, with footnote 8; Revelation principle), pp. 113–115. This page takes as a primitive that the signal's distribution depends on $(\theta_t, a_t)$ only through a continuously differentiable $f_t$; the source derives that representation from its assumption that the agent can locally offset a change of type by a change of action (Section 2 and footnote 7), an assumption used for the deviation strategies of Section 3.1. This page assumes the densities are positive so that the maps $\psi_t$ exist. The payment rule takes signals as arguments, $p : E^T \times S^T \to \mathbb{R}$, following the source's definition of a direct mechanism. Read in the published version (open access).
