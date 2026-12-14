# Economy with collateralized securities

There are two dates, $0$ and $1$, and $S\ge1$ states of nature at date $1$; the *spots* are $0, 1, \dots, S$. In each spot $L \ge 1$ commodities are traded, so the commodity space is $\mathbb{R}^{L(1+S)}$, and spot prices lie in $\mathbb{R}^{L(1+S)}_{++}$. Goods may be durable: a continuous map $F : \{1, \dots, S\} \times \mathbb{R}^L \to \mathbb{R}^L$, linear and positive in its second argument, gives what remains, $F_s(x_0) = F(s, x_0)$, in state $s$ of a bundle $x_0$ used at date $0$; commodity $0\ell$ is *perishable* if $F(s, \delta_{0\ell}) = 0$ for every $s$. There are $I\ge1$ consumers. Consumer $i = 1, \dots, I$ has consumption set $\mathbb{R}^{L(1+S)}_+$, endowment $e^i$ and utility $u_i$.

A *collateralized security* is a pair $(A, c)$ of a continuous promise $A : \{1, \dots, S\} \times \mathbb{R}^{L(1+S)}_{++} \to \mathbb{R}_+$, in units of account, and a collateral requirement $c \in \mathbb{R}^L_+$ of date-$0$ commodities that a seller of one share must hold. Promises are enforced only by the collateral, so one share delivers

$$\operatorname{Del}((A, c), s, p) = \min\{A(s, p),\ p_s \cdot F(s, c)\}$$

in state $s$. Given securities $(A^j, c^j)$, $j = 1, \dots, J$, a portfolio $\theta \in \mathbb{R}^J$ delivers

$$\operatorname{Del}(\theta, s, p) = \sum_j \theta_j \operatorname{Del}((A^j, c^j), s, p),$$

and sales $\psi \in \mathbb{R}^J_+$ require holding $\operatorname{Coll}(\psi) = \sum_j \psi_j c^j$. The economy satisfies: $e + (0, F(e_0)) \gg 0$ for $e = \sum_i e^i$; each $e^i$ is componentwise nonnegative and nonzero; each $u_i$ is continuous, quasi-concave and weakly monotone, and strictly monotone in date-$1$ consumption and in date-$0$ consumption of perishable goods.

At commodity prices $p$ and security prices $q \in \mathbb{R}^J_+$, the *budget set* of a consumer with endowment $e$ is the set of plans $(x, \varphi, \psi)$, with $x \in \mathbb{R}^{L(1+S)}_+$ and security purchases and sales $\varphi, \psi \in \mathbb{R}^J_+$, such that

$$p_0 \cdot x_0 + q \cdot \varphi \le p_0 \cdot e_0 + q \cdot \psi, \qquad x_0 \ge \operatorname{Coll}(\psi),$$

$$p_s \cdot x_s + \operatorname{Del}(\psi, s, p) \le p_s \cdot e_s + p_s \cdot F_s(x_0) + \operatorname{Del}(\varphi, s, p) \quad (s = 1, \dots, S).$$

A *collateral equilibrium* consists of prices $p \in \mathbb{R}^{L(1+S)}_{++}$ and $q \in \mathbb{R}^J_+$ and plans $(x^i, \varphi^i, \psi^i)$ in the consumers' budget sets such that commodity markets clear, $\sum_i x^i = \sum_i e^i + \sum_i (0, F(e^i_0))$, security markets clear, $\sum_i \varphi^i = \sum_i \psi^i$, and each plan maximizes $u_i$ over consumer $i$'s budget set.

Unlike the standard model of incomplete markets, a seller must hold the collateral at date $0$ and deliveries are capped by the collateral's value, so default is part of the model and the collateral requirements limit borrowing.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 2 (dates, commodities and durability, consumers, collateralized securities and deliveries, Assumptions 1–3, budget sets and Section 2.7, collateral equilibrium) and Section 3 (Theorem 1, existence).
