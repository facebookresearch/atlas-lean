# Convexity of optimal routing in RFMIO networks

This page concerns the choice of connection weights in a network of ribosome flow models with input and output, fed by a source and possibly containing feedback loops. It asks whether routing the flows so as to maximize the network's steady-state output can be posed as a tractable optimization problem.

**Building block.** The ribosome flow model with input and output (RFMIO) of length $n$ with rates $\lambda_0, \dots, \lambda_n > 0$ and input $u(t) > 0$ is

$$\dot x_1 = u\lambda_0(1 - x_1) - \lambda_1 x_1 (1 - x_2), \qquad \dot x_i = \lambda_{i-1} x_{i-1}(1 - x_i) - \lambda_i x_i (1 - x_{i+1}) \ (2 \le i \le n-1),$$

$$\dot x_n = \lambda_{n-1} x_{n-1}(1 - x_n) - \lambda_n x_n, \qquad y = \lambda_n x_n,$$

with occupancies $x_i \in [0,1]$; $y$ is the ribosome exit (protein production) rate.

**Network.** Take $m$ RFMIOs, RFMIO $j$ with dimension $n_j$, input $u_j$ and output $y_j$, and a source of rate $y_0 > 0$. With weights $v_{k,j} \in [0,1]$ ($k \in \{0, \dots, m\}$, $j \in \{1, \dots, m+1\}$) set

$$u_j = \sum_{k=0}^m v_{k,j}\, y_k, \qquad y := y_{m+1} = \sum_{j=1}^m v_{j,m+1}\, y_j .$$

The network is **feasible** if every $v_{k,j} \in [0,1]$ and $\sum_{j=1}^{m+1} v_{k,j} = 1$ for each $k$ (each output is distributed, not created); the weights of a feasible network are **feasible weights**. Feedback loops (for example ribosome recycling from an output back to an input) are allowed. $y_{ss} = \lim_{t\to\infty} y(t)$ denotes the steady-state network output, a function of the weights. The **reparametrization of the inputs by the flows they carry** takes as variables, in place of the weights $v_{k,j}$, the flows $w_{k,j} = v_{k,j}\, y_k$ entering the inputs, so that $u_j = \sum_k w_{k,j}$ and each flow is bounded by the output it is drawn from; for a feedback loop $u = y_0 + v y$, with $v$ the weight of the loop, this is $u = y_0 + w$ with $0 \le w \le y$.

**Theorem.** Maximizing $y_{ss}$ over feasible weights can be cast as a convex optimization problem through a reparametrization of the inputs by the flows they carry (for example $u = y_0 + w$ with $0 \le w \le y$ for a feedback loop).

## Expansion

The reparametrization is needed because, in a network with feedback, $y_{ss}$ need not be concave in the original weights. In the source's Example 3, the one-site RFMIO $\dot x_1 = (1 - x_1)u - x_1$ with $u = 0.1 + v y$ has a steady output that is convex, not concave, in $v$, but in the variable $w = vy$ it is the strictly concave $(0.1 + w)/(1.1 + w)$ on a convex feasible set; the optimum $v^* = 1$ gives $y_{ss}^* = 0.2702$, so the optimal weights are recovered from the solution of the reparametrized problem.

Concavity in the flow variables comes from the concavity of the single-RFM production rate $\sigma^{-2}$ in the rates, where $\sigma$ is the Perron eigenvalue of the symmetric tridiagonal matrix with zero diagonal and off-diagonal entries $(u\lambda_0)^{-1/2}, \lambda_1^{-1/2}, \dots, \lambda_n^{-1/2}$. Splitting a common ribosome pool between two transcripts puts more of the pool on the faster mRNA. In the yeast example (a heterologous GFP gene and an endogenous gene) the optimal share is $v^* = 0.4311$.

The source's Theorem 3 goes further and states that the problem can be cast as a strictly convex one with a unique optimal solution; this page states only the convexity of the source's Proposition 1.

## Sources

- I. Nanikashvili, Y. Zarai, A. Ovseevich, T. Tuller, M. Margaliot, "Networks of ribosome flow models for modeling and analyzing intracellular traffic", Scientific Reports 9 (2019) 1703, Proposition 1 (with Example 3), <https://doi.org/10.1038/s41598-018-37864-1>, PMCID: PMC6368613.
