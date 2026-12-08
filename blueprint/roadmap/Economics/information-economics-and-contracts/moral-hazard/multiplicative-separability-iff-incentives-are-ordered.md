# Multiplicative separability iff incentives are ordered

An agent with private type $\theta \in \Theta$ chooses an effort $e \in E$, where $\Theta$ is a nonempty topological space carrying a probability measure $\mu$ on its Borel sets and $E$ is a nonempty compact metric space. Output takes one of finitely many values $x_1 < \dots < x_N$, and a type-$\theta$ agent who exerts effort $e$ produces $x_i$ with probability $p^\theta_{e,i}$; write $p^\theta_e = (p^\theta_{e,1}, \dots, p^\theta_{e,N})$, and assume that each map $(e, \theta) \mapsto p^\theta_{e,i}$ is continuous and that $p^\theta_{e,i} \ge \underline p$ for all $\theta$, $e$ and $i$, for some $\underline p > 0$. A *contract* is a vector $w \in \mathbb{R}^N$ of payments, $w_i$ paid on output $x_i$; it satisfies *limited liability* if $w_i \ge 0$ for all $i$. Under contract $w$, the expected payment gain of moving from effort $\tilde e$ to effort $e$ for type $\theta$ is

$$
\Delta^\theta_{e,\tilde e}(w) = \sum_{i=1}^N \left(p^\theta_{e,i} - p^\theta_{\tilde e,i}\right) w_i .
$$

The family $(p^\theta_e)$ satisfies *multiplicative separability* (MS) if there are functions $h$ on $\{x_1, \dots, x_N\}$ and $I : E \times \Theta \to \mathbb{R}$ with

$$
p^\theta_{e,i} + I(e, \theta)\, h(x_i) = p^\theta_{\tilde e,i} + I(\tilde e, \theta)\, h(x_i) \quad \text{for all } e, \tilde e \in E,\ \theta \in \Theta,\ i,
$$

that is,

$$
p^\theta_e - p^\theta_{\tilde e} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h
$$

as vectors. It is *ordered in terms of incentives* if, for any two contracts $w, \tilde w$ satisfying limited liability, whenever some $\theta_0, e_0, \tilde e_0$ with $p^{\theta_0}_{e_0} \neq p^{\theta_0}_{\tilde e_0}$ have

$$
\Delta^{\theta_0}_{e_0,\tilde e_0}(w) = \Delta^{\theta_0}_{e_0,\tilde e_0}(\tilde w),
$$

then $\Delta^\theta_{e,\tilde e}(w) = \Delta^\theta_{e,\tilde e}(\tilde w)$ for all $\theta \in \Theta$ and $e, \tilde e \in E$.

**Theorem.** The family $(p^\theta_e)$ satisfies multiplicative separability if and only if it is ordered in terms of incentives.

If one type is indifferent between two contracts as far as the incentive to move between two efforts goes, then so is every type for every pair of efforts: contracts are ranked by their incentives in the same way for all types.

*Why.* Each $\Delta^\theta_{e,\tilde e}$ is the linear functional $w \mapsto (p^\theta_e - p^\theta_{\tilde e}) \cdot w$. Under MS every such functional is a multiple of $w \mapsto h \cdot w$, so equality at one nonzero functional forces equality at all of them. Conversely, if the family is ordered and some $\varphi_0 = \Delta^{\theta_0}_{e_0,\tilde e_0}$ is nonzero, write any $w \in \mathbb{R}^N$ as $w^+ - w^-$ with $w^\pm \ge 0$: $\varphi_0(w) = 0$ gives $\varphi_0(w^+) = \varphi_0(w^-)$, so every $\varphi = \Delta^\theta_{e,\tilde e}$ has $\varphi(w^+) = \varphi(w^-)$, i.e. $\varphi(w) = 0$. Thus $\ker \varphi_0 \subseteq \ker \varphi$. Pick $v$ with $\varphi_0(v) = 1$; every $w$ equals $\varphi_0(w)\, v + (w - \varphi_0(w)\, v)$ with the second term in $\ker \varphi_0$, so $\varphi(w) = \varphi(v)\, \varphi_0(w)$. Taking $h = p^{\theta_0}_{e_0} - p^{\theta_0}_{\tilde e_0}$ and $I(e, \theta) = -\sum_i v_i\, p^\theta_{e,i}$ gives

$$
p^\theta_e - p^\theta_{\tilde e} = \left[I(\tilde e, \theta) - I(e, \theta)\right] h.
$$

If every $\Delta^\theta_{e,\tilde e}$ is zero, MS holds with $h = 0$.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

The argument above uses only the linear-algebra step it writes out: a linear functional on $\mathbb{R}^N$ that vanishes on the kernel of a nonzero linear functional $\varphi_0$ is a scalar multiple of $\varphi_0$.

## Sources

- D. Gottlieb and H. Moreira, "Simple contracts with adverse selection and moral hazard", *Theoretical Economics* 17(3) (2022), 1357–1401, <https://doi.org/10.3982/te2992>: Section 2 (model, limited liability), Definition 1 (multiplicative separability), and Appendix C, Definition 3 and Proposition 4 with its proof. The theorem is the equivalence of its conditions (i) and (ii). The conditions on $\Theta$, $E$ and the output probabilities are those of the source's Assumption 1 that concern them. Read in the published version (open access, CC BY-NC 4.0).
