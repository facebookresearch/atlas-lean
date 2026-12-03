# Sequential compression can first reduce and then raise systemic risk

Consider five nodes with the liabilities matrix

$$
X = \begin{pmatrix} 0 & 1 & 1 & 1 & 0 \\ 1 & 0 & 1 & 0 & 0 \\ 1 & 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 & 1 \\ 0 & 0 & 0 & 0 & 0 \end{pmatrix},
$$

payment obligations $L = X$ ($V = 1$), liquidity buffers $b = (0, 0.25, 0.25, 0.5, 0)$ that compression leaves unchanged ($\gamma = 0$), and the Eisenberg–Noe valuation function $\mathbb{V}^{\text{EN}}(y) = \min\{1, y^+\}$ with $k = 0$ ([special valuation functions](special-valuation-functions.md)), as in [portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md). Write $x_j = \mathbb{V}^{\text{EN}}((E_j + \bar L_j)/\bar L_j)$ for the fraction of its obligations that node $j$ pays. The *red* cycle has edges $(1, 2), (2, 3), (3, 1)$ and the *blue* cycle $(1, 3), (3, 2), (2, 1)$; both have maximal capacity $1$, and the blue cycle is still a conservative compression network cycle with maximal capacity $1$ after the red one is compressed.

**Theorem.** The re-evaluated equity of each of the following systems is unique, hence it is the greatest re-evaluated equity, and:

1. without compression: $x = (0.5, 0.75, 0.75, 1)$ for nodes $1, \dots, 4$, and the defaulting nodes are $\{1, 2, 3\}$;
2. after compressing the red cycle with $\mu = 1$: $x = (0.5, 1, 0.75, 1)$, and the defaulting nodes are $\{1, 3\}$, so this compression reduces systemic risk;
3. after compressing the red and then the blue cycle, each with $\mu = 1$: $x_1 = 0$ and $x_4 = 0.5$, nodes $2$ and $3$ owe nothing, and the defaulting nodes are $\{1, 4\}$. Node $4$, which is on neither cycle, defaults only after the second compression, so the second compression is harmful.

*Proof.* Node $5$ owes nothing and never defaults. Node $4$ owes $1$ to node $5$ and is owed $L_{14}$ by node $1$, so $E_4 = 0.5 + x_1 L_{14} - 1$ in each system. A node $i$ defaults when $E_i < 0$.

1. $\bar L = (3, 2, 2, 1, 0)$, and $x_1 = \min\{1, ((x_2 + x_3) - 3 + 3)/3\} = (x_2 + x_3)/3 \le 2/3$, $x_2 = \min\{1, (0.25 + x_1 + x_3)/2\}$ and $x_3 = \min\{1, (0.25 + x_1 + x_2)/2\}$ (all arguments are non-negative). Since $x_1 \le 2/3$ and $x_3 \le 1$, $(0.25 + x_1 + x_3)/2 < 1$, so the minima are not active. Subtracting the equations for $x_2$ and $x_3$ gives $x_2 - x_3 = (x_3 - x_2)/2$, so $x_2 = x_3 = y$ with $y = 0.25 + x_1$, and then $x_1 = 2y/3$ gives $x_1 = 0.5$ and $y = 0.75$. So the solution is unique, with $E = (-1.5, -0.5, -0.5, 0, 1)$ and $x_4 = 1$.
2. The red compression lowers $X_{12}, X_{23}, X_{31}$ to $0$: $\bar L = (2, 1, 1, 1, 0)$, node $1$ owes $1$ to nodes $3$ and $4$, node $2$ owes $1$ to node $1$, node $3$ owes $1$ to node $2$. Then $x_1 = \min\{1, x_2/2\} = x_2/2$, $x_2 = \min\{1, 0.25 + x_3\}$ and $x_3 = \min\{1, 0.25 + x_1 \cdot 1\} = 0.25 + x_1$. Hence $x_2 = \min\{1, 0.5 + x_2/2\}$: if $x_2 < 1$ this forces $x_2 = 1$, so $x_2 = 1$, $x_1 = 0.5$ and $x_3 = 0.75$. So $E = (-1, 0, -0.25, 0, 1)$ and $x_4 = 1$.
3. The blue compression then lowers $X_{13}, X_{32}, X_{21}$ to $0$: node $1$ owes only $1$ to node $4$ and is owed nothing, and nodes $2$ and $3$ owe nothing. Then $E_1 = -1$ and $x_1 = 0$, $E_4 = 0.5 - 1 = -0.5$ and $x_4 = 0.5$, $E_2 = E_3 = 0.25$ and $E_5 = 0.5$. $\square$

In system 3 node $1$ repays a strictly smaller proportion than in system 2, as part 3(b) of the [portfolio compression and systemic risk](portfolio-compression-and-systemic-risk.md) theorem requires of a harmful compression.

## Depends on

- [Portfolio compression in a payment network](portfolio-compression-in-a-payment-network.md): payment systems, compression and default.
- [Special valuation functions](special-valuation-functions.md): the Eisenberg–Noe valuation function.

## Proof depends on

- The page states and checks every step.

## Sources

- L. A. M. Veraart, “When does portfolio compression reduce systemic risk?”, *Mathematical Finance* 32(3) (2022), 727–778, <https://doi.org/10.1111/mafi.12346>; published open-access version in the LSE repository: <https://researchonline.lse.ac.uk/id/eprint/113638/3/Mathematical_Finance_2022_Veraart_When_does_portfolio_compression_reduce_systemic_risk.pdf>: Section 4.6, the liabilities matrix (39), the liquidity buffer $A^{(2)}$ of Table 1, and Example 4.15 with (40)–(44).
