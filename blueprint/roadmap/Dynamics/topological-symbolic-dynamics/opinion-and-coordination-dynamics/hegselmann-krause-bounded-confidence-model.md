# Hegselmann–Krause bounded-confidence opinion model

For $n \ge 1$ agents with opinions $x_i(t) \in \mathbb{R}^d$ ($d \ge 1$) and confidence radius $\varepsilon > 0$, the **synchronous Hegselmann–Krause model** updates each agent's opinion at step $t + 1$ to the uniform average of all opinions within Euclidean distance $\varepsilon$ of $x_i(t)$.

## Definition

Fix integers $n \ge 1$, $d \ge 1$, and a confidence bound $\varepsilon > 0$. Given an initial opinion profile $x(0) = (x_1(0), \dots, x_n(0)) \in (\mathbb{R}^d)^n$, define for each $t \in \mathbb{Z}_{\ge 0}$ and $i \in \{1, \dots, n\}$ the **$\varepsilon$-confidence neighborhood**

$$
N_i(t) = \bigl\{j \in \{1, \dots, n\} : \|x_j(t) - x_i(t)\|_2 \le \varepsilon\bigr\}.
$$

Note that $i \in N_i(t)$, so $|N_i(t)| \ge 1$ always. The **synchronous Hegselmann–Krause dynamics** updates every agent simultaneously by

$$
x_i(t + 1) = \frac{1}{|N_i(t)|} \sum_{j \in N_i(t)} x_j(t) \qquad (1 \le i \le n).
$$

Equivalently, $x(t + 1) = A(x(t))\, x(t)$, where $A(x)$ is the state-dependent row-stochastic averaging matrix with entries $A_{ij}(x) = |N_i(x)|^{-1}$ for $j \in N_i(x)$ and $0$ otherwise. The **interaction graph** at step $t$ is the undirected simple graph $G(t)$ on $\{1, \dots, n\}$ with edges $\{i, j\}$ whenever $i \ne j$ and $\|x_j(t) - x_i(t)\|_2 \le \varepsilon$.

## Depends on

- [DeGroot opinion dynamics](../../../Probability/not-yet-classified/part-04/de-groot/degroot-opinion.md)

## Proof depends on

None.

## Sources

- R. Hegselmann and U. Krause, ["Opinion dynamics and bounded confidence: models, analysis and simulation"](https://www.jasss.org/5/3/2.html), *Journal of Artificial Societies and Social Simulation* 5 (2002), no. 3, paper 2.
- V. D. Blondel, J. M. Hendrickx, and J. N. Tsitsiklis, ["On Krause's multi-agent consensus model with state-dependent connectivity"](https://doi.org/10.1109/TAC.2009.2024564), *IEEE Transactions on Automatic Control* 54 (2009), no. 11, 2586–2597, Section II.
