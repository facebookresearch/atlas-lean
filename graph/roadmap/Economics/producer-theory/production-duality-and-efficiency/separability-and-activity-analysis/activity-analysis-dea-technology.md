# Linear activity analysis and DEA technology

Activity analysis builds a technology from finitely many basic processes that can be run at nonnegative intensities. Data envelopment analysis uses the same construction with observed decision-making units as activities, under constant or variable returns.

**Setting.** Let $a_1,\dots,a_k\in\mathbb{R}^m$ be activity vectors (netputs: positive entries are outputs, negative entries inputs) and $A=[a_1\cdots a_k]$. For DEA, let $n$ observed units have inputs $X=[x_1\cdots x_n]\in\mathbb{R}^{p\times n}_+$ and outputs $Y=[y_1\cdots y_n]\in\mathbb{R}^{q\times n}_+$.

**Definition (activity analysis technology).** The linear technology is the polyhedral cone

$$
T_A=\{A\lambda:\lambda\in\mathbb{R}^k_+\}.
$$

**Definition (DEA technologies).** The constant-returns and variable-returns technologies are

$$
T_C=\{(x,y):x\ge X\lambda,\ y\le Y\lambda,\ \lambda\in\mathbb{R}^n_+\},
$$

$$
T_V=\{(x,y):x\ge X\lambda,\ y\le Y\lambda,\ \lambda\in\mathbb{R}^n_+,\ \textstyle\sum_j\lambda_j=1\}.
$$

**Conventions.** Inequalities between vectors are componentwise. $T_C$ is a closed convex cone and $T_V\subseteq T_C$ is closed and convex; both contain every observed $(x_j,y_j)$ and satisfy free disposal of inputs and outputs.

## Depends on

None.

## Proof depends on

None.

## Sources

- Charnes, Cooper and Rhodes (1978), Measuring the efficiency of decision making units, European Journal of Operational Research 2(6), 429-444: [doi:10.1016/0377-2217(78)90138-8](https://doi.org/10.1016/0377-2217(78)90138-8)
- Banker, Charnes and Cooper (1984), Some models for estimating technical and scale inefficiencies in data envelopment analysis, Management Science 30(9), 1078-1092: [doi:10.1287/mnsc.30.9.1078](https://doi.org/10.1287/mnsc.30.9.1078)
