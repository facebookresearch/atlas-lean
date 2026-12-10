# Convex risk-constrained resource minimization

This page concerns choosing, stage by stage, how far to lower edge spreading rates and raise node recovery rates in a network SIS process so as to use as little resource as possible while a certified bound on outbreak risk stays below a given level. It asks whether this problem can be posed as a convex program.

**Setting.** On a graph with $n$ nodes, an SIS process runs with step length $h > 0$, spreading rates $\beta_{ij}^k$ on edges $(i,j)$ and recovery rates $\delta_i^k$ at nodes, at stages $k = 1,\dots,K$. The rates obey $0 < \underline\beta_{ij}^k \le \beta_{ij}^k \le \bar\beta_{ij}^k$ and $0 < \underline\delta_i^k \le \delta_i^k \le \bar\delta_i^k < \bar\Delta$, where $\bar\Delta$ is a fixed constant. The unmodified rates are $\bar\beta_{ij}^1$ and $\underline\delta_i^1$, and the changes persist: $\bar\beta_{ij}^k = \beta_{ij}^{k-1}$ and $\underline\delta_i^k = \delta_i^{k-1}$ for $k > 1$. Linearizing at the disease-free state gives $x^{k+1} = A^k x^k$, where $x^k$ is the vector of infection probabilities at stage $k$, $a^k_{ii} = 1 - h\delta_i^k$, $a^k_{ij} = h\beta_{ij}^k$ for edges $(i,j)$, and $a^k_{ij} = 0$ otherwise. For a nonnegative cost row vector $C = [c_1,\dots,c_n]$ and discount $\alpha \in (0,1]$, elementwise nonnegative row vectors $p^k = [p_1^k,\dots,p_n^k]$ with $p^k \ge C + \alpha\, p^{k+1} A^k$ for $k = 1,\dots,K-1$ and $p^K \ge C + \alpha\, p^K A^K$ (elementwise) bound the discounted outbreak cost by $p^1 x^1$. With $\hat x^1 = E[x^1]$ the expected initial state, $p_i^1 \hat x_i^1$ is the certified risk at node $i$.

**Resource model.** The reductions are encoded as $u_{ij} = f_{ij}(\beta_{ij})$ and $v_i = g_i(\bar\Delta - \delta_i)$, with the logarithmic resource models $f_{ij}(\beta_{ij}^k) = w_{ij}\log(\bar\beta_{ij}^k/\beta_{ij}^k)$ and $g_i(\bar\Delta - \delta_i^k) = w_{ii}\log\frac{\bar\Delta - \underline\delta_i^k}{\bar\Delta - \delta_i^k}$ with weights $w_{ij}, w_{ii} > 0$, whose costs lie in $[0, w_{ij}\log(\bar\beta_{ij}^k/\underline\beta_{ij}^k)]$ and $[0, w_{ii}\log((\bar\Delta - \underline\delta_i^k)/(\bar\Delta - \bar\delta_i^k))]$; the source's (24) prints the second range as $[0, w_{ii}\log((1 - \underline\delta_i^k)/(1 - \bar\delta_i^k))]$, which agrees with its resource model (12) only when $\bar\Delta = 1$. The superscript $k$ on $u_{ij}^k$, $v_i^k$ and $y_i^k$ marks the stage.

**Problem.** Risk-constrained resource minimization asks, given a risk level $\gamma$, for $p^k$, $\beta^k$, $\delta^k$ ($k = 1,\dots,K$) that minimize the allocated resource $\sum_{ij} f_{ij}(\beta_{ij}^k) + \sum_i g_i(\bar\Delta - \delta_i^k)$ subject to $p^k \ge 0$, the two dynamic-programming inequalities above, the rate bounds, and a bound set by $\gamma$ on the certified risk of every node $i$. The source writes this bound as $p_i^1\hat x_i^1 \le \gamma$ in the problem and as $\log \hat x_i^1 + y_i^1 \le \gamma$ after the substitution below, so there $\gamma$ bounds the logarithm of the risk. The source keeps the total budget $\Gamma_{\mathrm{tot}}$ on the resources summed over all stages as a constraint.

**Proposition.** Suppose $h\bar\Delta < 1$. Substitute $y_i = \log p_i$ and encode the reductions as $u_{ij} = f_{ij}(\beta_{ij})$ and $v_i = g_i(\bar\Delta - \delta_i)$. Then minimizing the total resource $\sum_{ij} u_{ij}^k + \sum_i v_i^k$ subject to a certified risk bound $\log \hat x_i^1 + y_i^1 \le \gamma$ becomes a convex exponential-cone program.

The $\ell_1$-type resource costs promote sparse allocations.

## Depends on

- [Linear cost-to-go bound on SIS outbreak cost](linear-cost-to-go-bound-on-sis-outbreak-cost.md)

## Proof depends on

None.

## Expansion

The constraints are posynomial in $p$ and in the transformed rates, so the exponential change of variables turns the bilinear dynamic-programming inequalities into log-sum-exp constraints, which are convex.

## Sources

- Vera L. J. Somers, Ian R. Manchester, "Multi-Stage Sparse Resource Allocation for Control of Spreading Processes over Networks", in 2022 American Control Conference (ACC) (2022), 3632–3639, <https://doi.org/10.23919/acc53348.2022.9867834>. Published version of arXiv:2110.07755, cited next; locators there refer to the arXiv version.
- Vera L. J. Somers, Ian R. Manchester, "Multi-Stage Sparse Resource Allocation for Control of Spreading Processes over Networks", arXiv (2021). Proposition 3 (Section IV). <https://doi.org/10.48550/arXiv.2110.07755>
