# Risk-sharing contracts under renegotiation

Let $\theta \in [\underline\theta, \bar\theta] \subset \mathbb{R}$ be a state that both parties observe ex post, distributed by $F$, and let a mechanism as in [mechanisms followed by renegotiation](mechanisms-followed-by-efficient-renegotiation.md) prescribe $(x, t_1, t_2)$ with $x$ in a compact interval $X = [\underline x, \bar x] \subset \mathbb{R}$. The monetary payoffs from $(x, t_1, t_2)$ before renegotiation are $v_i(x, \theta) + t_i$, where $v_i$ is continuous in $x$ and $\partial v_i / \partial\theta$ exists and is continuous in $(x, \theta)$; $S(\theta) = \max_{x \in X}(v_1(x, \theta) + v_2(x, \theta))$ is continuously differentiable; renegotiation is efficient and gives party $i$ the share $\lambda_i > 0$ of its surplus, $\lambda_1 + \lambda_2 = 1$, so that party $i$'s payoff is $u_i(x, \theta) + t_i$ with $u_i = \lambda_{-i}v_i - \lambda_i v_{-i} + \lambda_i S$. Each party has a strictly increasing concave Bernoulli utility $W_i$ and evaluates a utility mapping $(U_1, U_2)$, $U_1 + U_2 = S$, by $\mathbb{E}_\theta W_i(U_i(\theta))$. Uncertainty *affects only party 1's utility* if $v_2(x, \theta) = v_2(x)$. A utility mapping has the *Borch form* if $U_1 = f_1 \circ S$ and $U_2 = S - U_1$ for a differentiable $f_1$ with $\rho_1 = f_1' \in [0, 1]$, and then $\rho_2 = 1 - \rho_1$; the parties have constant absolute risk aversion if $W_i(U) = -e^{-r_i U}/r_i$ with $r_i > 0$.

## Depends on

- [Mechanisms followed by efficient renegotiation](mechanisms-followed-by-efficient-renegotiation.md)

## Proof depends on

None: the page introduces every object it uses.

## Sources

- I. Segal and M. D. Whinston, "The Mirrlees approach to mechanism design with renegotiation (with applications to hold-up and risk sharing)", *Econometrica* 70(1) (2002), 1–45: Section 4, the risk-sharing model, (22), the Borch condition and the sharing derivatives $\rho_i$. The source notes that every Pareto optimal utility mapping has the form $U_i = f_i(S)$ with nondecreasing sharing functions $f_i$ (Borch 1962), and that under constant absolute risk aversion $\rho_i \equiv r_i^{-1}/(r_1^{-1} + r_2^{-1})$.
