# Friedkin–Johnsen stubborn-agent opinion model

Let $W \in \mathbb{R}^{n \times n}$ ($n \ge 1$) be a row-stochastic social influence matrix, $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_n)$ a diagonal matrix of susceptibilities $\lambda_i \in [0, 1]$, and $u \in \mathbb{R}^n$ an anchor vector of innate opinions. The **Friedkin–Johnsen model** updates opinions synchronously by $x(t + 1) = \Lambda W x(t) + (I - \Lambda) u$.

## Definition

Fix an integer $n \ge 1$, a row-stochastic matrix $W = (w_{ij}) \in \mathbb{R}^{n \times n}$ ($w_{ij} \ge 0$, $\sum_{j=1}^n w_{ij} = 1$), a susceptibility vector $\lambda = (\lambda_1, \dots, \lambda_n) \in [0, 1]^n$ with $\Lambda = \operatorname{diag}(\lambda_1, \dots, \lambda_n)$, and an innate (anchor) opinion vector $u \in \mathbb{R}^n$. Given an initial state $x(0) \in \mathbb{R}^n$ (commonly $x(0) = u$), the **Friedkin–Johnsen discrete-time opinion process** $(x(t))_{t \ge 0}$ is defined recursively by

$$
x(t + 1) = \Lambda W x(t) + (I - \Lambda) u \qquad (t \in \mathbb{Z}_{\ge 0}).
$$

Agent $i$ is called **stubborn** (or anchored) if $\lambda_i < 1$ (with weight $1 - \lambda_i > 0$ placed on the innate opinion $u_i$), **completely stubborn** if $\lambda_i = 0$ (so $x_i(t) = u_i$ for all $t \ge 1$), and **susceptible** if $\lambda_i = 1$. When $\Lambda = I$ ($\lambda_i = 1$ for all $i$), the dynamics reduces to the DeGroot averaging model $x(t) = W^t x(0)$.

## Depends on

- [DeGroot opinion dynamics](../../../Probability/not-yet-classified/part-04/de-groot/degroot-opinion.md)

## Proof depends on

None.

## Sources

- N. E. Friedkin and E. C. Johnsen, ["Social influence and opinions"](https://doi.org/10.1080/0022250X.1990.9990069), *Journal of Mathematical Sociology* 15 (1990), no. 3–4, 193–206, Equations (1)–(3).
- S. E. Parsegov, A. V. Proskurnikov, R. Tempo, and N. E. Friedkin, ["Novel multidimensional models of opinion dynamics in social networks"](https://doi.org/10.1109/TAC.2016.2613905), *IEEE Transactions on Automatic Control* 62 (2017), no. 5, 2270–2285, Section II.
