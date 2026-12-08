# Bang-bang optimal isolation, at most two switches

This page is about the shape of the optimal isolation strategy in an SIR model whose infectious period has an Erlang distribution with $n$ stages. It asks which time profiles an optimal isolation rate can have when the cost combines isolation effort and new infections up to disease extinction.

Consider the [optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md). The infected compartment is split into $n \ge 1$ stages in series. $S$ is the number of susceptible units and $I_j$ is the number of infected units in stage $j$. $Y_k = \sum_{j=1}^k I_j$ is the cumulative number of infected units in the first $k$ stages, so $Y_n = I$ is the total number of infected units. Let $\beta > 0$ be the transmission rate, $\mu = n\gamma$ the rate of passage between stages (with $1/\gamma$ the mean infectious period), and $u(t)$ the isolation rate of infected units at any stage. The state $x = (S, Y_1, \dots, Y_n)$ obeys

$$\dot S = -\beta S Y_n, \qquad \dot Y_1 = \beta S Y_n - (\mu + u) Y_1, \qquad \dot Y_k = \beta S Y_n - u Y_k - \mu (Y_k - Y_{k-1}), \quad k = 2, \dots, n,$$

written $\dot x = f(x) + u\, g(x)$ with $g(x) = (0, -Y_1, \dots, -Y_n)^T$ and $f(x)$ the remaining terms. The control is $u(t) \in [0, u_{\max}]$, where $u_{\max} > 0$ is the maximal isolation rate. The cost is $J = \int_0^T (A u + \beta S Y_n)\, dt$. Here $A \ge 0$ is the ratio between the cost per time unit of isolation effort and the cost of one new infection. The terminal time $T$ is free: it is the disease extinction time, the first time at which $Y_n(T) = \varepsilon$, for a fixed constant $\varepsilon$ with $0 < \varepsilon < 1$ and $\varepsilon < Y_n(0)$. An optimal control $u^*$ is an admissible control that minimizes $J$. A control is bang-bang when it takes only the values $0$ and $u_{\max}$, and a switch is a time at which it jumps between these values.

**Theorem.** For every $n \ge 1$ the optimal control $u^*$ is bang-bang. If $u^* \not\equiv 0$, there are $\tau_1, \tau_2 \in [0, T]$ with $\tau_1 \le \tau_2$ such that

$$u^*(t) = \begin{cases} 0, & t \in [0, \tau_1), \\ u_{\max}, & t \in [\tau_1, \tau_2], \\ 0, & t \in (\tau_2, T]. \end{cases}$$

Hence, apart from "do nothing", the admissible profiles are: constant maximal isolation ($\tau_1 = 0$, $\tau_2 = T$); delayed isolation ($\tau_1 > 0$, $\tau_2 = T$); reactive isolation ($\tau_1 = 0$, $\tau_2 < T$); and an isolation window with two switches in $(0, T)$, always from $0$ to $u_{\max}$ and back.

## Depends on

- [Optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md)

## Proof depends on

- [Optimal isolation problem for the SIR model with Erlang infectious period](erlang-sir-isolation-control-problem.md)

## Expansion

With Hamiltonian $H = A u + \beta S Y_n + \lambda^T (f(x) + u g(x))$, the adjoint system $\dot\lambda = -\partial H / \partial x$, transversality $\lambda_S(T) = \lambda_{Y_k}(T) = 0$ for $k < n$ ($\lambda_{Y_n}(T)$ free) and $H \equiv 0$ (free final time), the control minimizes $H$ pointwise and is governed by the switching function

$$\psi = A - \sum_{k=1}^n \lambda_{Y_k} Y_k, \qquad \dot\psi = \beta S Y_n (1 - \lambda_S).$$

A singular arc would force $\psi = \dot\psi = \ddot\psi = 0$ on an interval, giving $\lambda_S = 1$ and, by the adjoint equations, $\lambda_{Y_k} = 0$ for all $k$; this contradicts $\psi = 0$ when $A > 0$ and the transversality $\lambda_S(T) = 0$ when $A = 0$. Next, $H(T) = 0$ and $\dot Y_n(T) < 0$ give $\lambda_{Y_n}(T) > 0$, and a backward-in-time argument shows $\lambda_{Y_k} \ge 0$ on $[0, T]$ and $\dot\lambda_S < 0$ throughout. A switch from $u_{\max}$ to $0$ followed by a switch back would need two zeros of $\dot\psi$, hence two times with $\lambda_S = 1$, impossible for strictly decreasing $\lambda_S$. This excludes three or more switches and fixes the order of two.

## Sources

- L. Bolzoni, R. Della Marca and M. Groppi, On the optimal control of SIR model with Erlang-distributed infectious period: isolation strategies, *J. Math. Biol.* 83 (2021), article 36, <https://doi.org/10.1007/s00285-021-01668-1>, PMCID PMC8456197. Theorem 2 (equation (13)).
