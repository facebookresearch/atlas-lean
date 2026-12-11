# Hold-up with ex ante investments and renegotiation

Two parties sign a contract, a mechanism as in [mechanisms followed by renegotiation](mechanisms-followed-by-efficient-renegotiation.md); then simultaneously choose investments $a_i \in A_i$, with $A_1, A_2$ compact connected subsets of Euclidean spaces, while a state $\varepsilon$ is drawn from a probability space $\mathcal E$; then, both observing $(a, \varepsilon)$, play the mechanism, which prescribes $(x, t_1, t_2)$ with $x$ in a compact connected metric space $X$ and $t_1 + t_2 = 0$; and finally bargain from this disagreement point, where party $i$ gets $v_i(x, a, \varepsilon) + t_i - \psi_i(a_i, \varepsilon)$. Bargaining is efficient with total surplus $S(a, \varepsilon)$ (before investment costs), and party $i$ receives the share $\lambda_i \ge 0$ of the renegotiation surplus, $\lambda_1 + \lambda_2 = 1$, so its post-renegotiation utility is $w_i(x, a, \varepsilon) + t_i$ with

$$
w_i(x, a, \varepsilon) = \lambda_{-i}v_i(x, a, \varepsilon) - \lambda_i v_{-i}(x, a, \varepsilon) + \lambda_i S(a, \varepsilon) - \psi_i(a_i, \varepsilon).
$$

*Condition A* holds if

$$
w_i(x, a, \varepsilon) = u_i(x, \phi(a), \varepsilon) + g_i(a, \varepsilon)
$$

for $i = 1, 2$, where $\phi : A_1 \times A_2 \to \mathbb{R}$, $g_i$ and $u_i$ are real-valued, $\phi$ and $a \mapsto \mathbb{E}_\varepsilon[g_i(a, \varepsilon)]$ are differentiable, $u_i(\cdot, \cdot, \varepsilon)$ is continuous in $x$, $\partial u_i / \partial \phi$ exists and is continuous in $(x, \phi)$, and $u_1 + u_2 = 0$. *Condition AA* holds if moreover $u_i(x, \phi, \varepsilon) = u_i(x, \theta(\phi, \varepsilon))$ for a real-valued $\theta$ with $\theta(\cdot, \varepsilon)$ differentiable, $u_i$ continuous in $x$ and $\partial u_i / \partial \theta$ existing and continuous in $(x, \theta)$. *Condition H$\pm$* holds, under Condition A, if for each $\phi$ there are $x^+(\phi), x^-(\phi) \in X$ with

$$
\partial u_1(x^-(\phi), \phi, \varepsilon)/\partial\phi \le \partial u_1(x, \phi, \varepsilon)/\partial\phi \le \partial u_1(x^+(\phi), \phi, \varepsilon)/\partial\phi
$$

for all $x \in X$ and $\varepsilon \in \mathcal E$.

Under Condition A, a contract determines, for each $(\phi, \varepsilon)$, the equilibrium value $U_i(\phi, \varepsilon)$ of $u_i(x, \phi, \varepsilon) + t_i$; it *sustains* $a^0 \in A_1 \times A_2$ if the expectations below exist and $a^0_i$ maximizes

$$
\mathbb{E}_\varepsilon[U_i(\phi(a_i, a^0_{-i}), \varepsilon) + g_i(a_i, a^0_{-i}, \varepsilon)]
$$

over $a_i \in A_i$ for $i = 1, 2$. A contract is *noncontingent* if it prescribes one outcome $(\hat x, \hat t_1, \hat t_2)$ regardless of messages. If a contract sustains $a^0$ in the interior of $A = A_1 \times A_2$ and $\mathbb{E}_\varepsilon U_i(\phi, \varepsilon)$ is differentiable in $\phi$, then for $i = 1, 2$

$$
\nabla_{a_i}\mathbb{E}_\varepsilon U_i(\phi(a^0), \varepsilon) + \nabla_{a_i}\mathbb{E}_\varepsilon g_i(a^0, \varepsilon) = 0. \tag{14}
$$

## Depends on

- [Mechanisms followed by efficient renegotiation](mechanisms-followed-by-efficient-renegotiation.md)

## Proof depends on

None: the first-order conditions follow from the definitions at an interior maximizer.

## Sources

- I. Segal and M. D. Whinston, "The Mirrlees approach to mechanism design with renegotiation (with applications to hold-up and risk sharing)", *Econometrica* 70(1) (2002), 1–45: Section 3, the timing, the post-renegotiation utilities (10), Conditions A and AA, Condition H$\pm$, sustained investments (13) and the first-order conditions (14). The normalization $u_1 + u_2 = 0$ is the one the source adopts without loss of generality.
