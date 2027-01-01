
# Overlapping-generations economy with bequests, education and borrowing constraints

Output is $Y_t = A H_t k_t^{\alpha}$ with $k_t = K_t/H_t$, $\alpha \in (0, 1)$, physical capital $K_t$ and human capital $H_t$ in efficiency units; the factor prices are $R(k) = \alpha A k^{\alpha - 1}$ (gross return, with full depreciation) and $w(k) = (1 - \alpha) A k^{\alpha}$.

Each period a generation of total mass one is born; each individual has one parent and one child and lives two periods. Unlike the source's continuum, the population here may have atoms, because only the masses of the two groups enter. In the first period she acquires human capital $h(e)$ from real education expenditure $e \ge 0$, where $h$ is continuous on $[0, \infty)$, differentiable on $(0, \infty)$, strictly increasing and strictly concave with $h(0) = 1$, $\lim_{e \to 0^+} h'(e) = \gamma < \infty$ and $\lim_{e \to \infty} h'(e) = 0$. In the second period she has wealth $I^i_{t+1} = w_{t+1} h^i_{t+1} + x^i_{t+1}$, where the inheritance $x^i_{t+1} = (b^i_t - e^i_t) R_{t+1}$ is the return on the part of her parent's transfer $b^i_t$ not spent on her education, and splits it between consumption $c^i_{t+1}$ and a transfer $b^i_{t+1} \ge 0$ to her child, maximizing

$$(1 - \beta)\log c^i_{t+1} + \beta \log(\theta + b^i_{t+1}), \qquad \beta \in (0, 1),\ \theta > 0,$$

subject to $c^i_{t+1} + b^i_{t+1} \le I^i_{t+1}$. Individuals cannot borrow: the education expenditure $e^i_t$ financed for the child of a member of generation $t - 1$ maximizes the child's second-period wealth $w_{t+1} h(e) + (b^i_t - e) R_{t+1}$ over $0 \le e \le b^i_t$.

In period $0$ a fraction $\lambda$ of adults (the rich, $R$) equally own the initial capital $K_0 > 0$ and the rest (the poor, $P$) own none; all have $h = 1$. As a modeling choice of this page, all members of a group make the same choices in every period, written $e^i_t$ and $b^i_t$ for $i \in \{R, P\}$, so that each group is followed through one representative member, and

$$K_{t+1} = \lambda(b^R_t - e^R_t) + (1 - \lambda)(b^P_t - e^P_t), \qquad H_{t+1} = \lambda h(e^R_t) + (1 - \lambda)h(e^P_t).$$

## Expansion

Statement prerequisites:

None: the definition is stated directly in terms of real numbers, functions, sets and measures; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- O. Galor and O. Moav, "From physical to human capital accumulation: inequality and the process of development", *Review of Economic Studies* 71(4):1001–1026, 2004, <https://doi.org/10.1111/0034-6527.00312>: Section 2.1 (production (1)–(2)), Section 2.2 (wealth (3)–(6), preferences (7), human capital (8), the education problem (9) with the borrowing constraint, and the transfer problem), and Section 2.3 (groups and aggregates (15)–(16)).
