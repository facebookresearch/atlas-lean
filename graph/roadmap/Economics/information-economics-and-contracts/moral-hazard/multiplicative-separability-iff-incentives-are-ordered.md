# Multiplicative separability iff incentives are ordered

Let $\Theta$ and $E$ be sets of types and efforts, let $N$ be a natural number, and let $p^\theta_e = (p^\theta_{e,1}, \dots, p^\theta_{e,N}) \in \mathbb{R}^N$ for every type $\theta \in \Theta$ and effort $e \in E$. A *contract* is a vector $w \in \mathbb{R}^N$ of payments, $w_i$ paid on output $i$; it satisfies *limited liability* if $w_i \ge 0$ for all $i$. Under contract $w$, the expected payment gain of moving from effort $\tilde e$ to effort $e$ for type $\theta$ is

$$
\Delta^\theta_{e,\tilde e}(w) = \sum_{i=1}^N \left(p^\theta_{e,i} - p^\theta_{\tilde e,i}\right) w_i .
$$

The family $(p^\theta_e)$ satisfies *multiplicative separability* (MS) if there are a vector $h \in \mathbb{R}^N$ and a function $I : E \times \Theta \to \mathbb{R}$ with

$$
p^\theta_{e,i} - p^\theta_{\tilde e,i} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h_i \quad \text{for all } e, \tilde e \in E,\ \theta \in \Theta,\ i,
$$

that is, $p^\theta_e - p^\theta_{\tilde e} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h$ as vectors. It is *ordered in terms of incentives* if, for any two contracts $w, \tilde w$ satisfying limited liability, whenever some $\theta_0, e_0, \tilde e_0$ with $p^{\theta_0}_{e_0} \neq p^{\theta_0}_{\tilde e_0}$ have

$$
\Delta^{\theta_0}_{e_0,\tilde e_0}(w) = \Delta^{\theta_0}_{e_0,\tilde e_0}(\tilde w),
$$

then $\Delta^\theta_{e,\tilde e}(w) = \Delta^\theta_{e,\tilde e}(\tilde w)$ for all $\theta \in \Theta$ and $e, \tilde e \in E$.

**Theorem.** The family $(p^\theta_e)$ satisfies multiplicative separability if and only if it is ordered in terms of incentives. The equivalence holds for every family of real vectors; in particular it holds for the output distributions of a model in which an agent of private type $\theta$ who exerts effort $e$ produces output $i$ with probability $p^\theta_{e,i}$.

*Why.* Each $\Delta^\theta_{e,\tilde e}$ is the linear functional $w \mapsto (p^\theta_e - p^\theta_{\tilde e}) \cdot w$. Under MS every such functional is a multiple of $w \mapsto h \cdot w$, so equality at one nonzero functional forces equality at all of them. Conversely, if the family is ordered and some $\varphi_0 = \Delta^{\theta_0}_{e_0,\tilde e_0}$ is nonzero, write any $w \in \mathbb{R}^N$ as $w^+ - w^-$ with $w^\pm \ge 0$: $\varphi_0(w) = 0$ gives $\varphi_0(w^+) = \varphi_0(w^-)$, so every $\varphi = \Delta^\theta_{e,\tilde e}$ has $\varphi(w^+) = \varphi(w^-)$, i.e. $\varphi(w) = 0$. Thus $\ker \varphi_0 \subseteq \ker \varphi$. Pick $v$ with $\varphi_0(v) = 1$; every $w$ equals $\varphi_0(w)\, v + (w - \varphi_0(w)\, v)$ with the second term in $\ker \varphi_0$, so $\varphi(w) = \varphi(v)\, \varphi_0(w)$. Taking $h = p^{\theta_0}_{e_0} - p^{\theta_0}_{\tilde e_0}$ and $I(e, \theta) = -\sum_i v_i\, p^\theta_{e,i}$ gives

$$
p^\theta_e - p^\theta_{\tilde e} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h.
$$

If every $\Delta^\theta_{e,\tilde e}$ is zero, MS holds with $h = 0$.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 2 (model, limited liability), Definition 1 (multiplicative separability), and Appendix C, Definition 3 and Proposition 4 with its proof. The theorem is the equivalence of its conditions (i) and (ii). Read in the published version (open access, CC BY-NC 4.0).
