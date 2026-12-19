# One assembly at the factory gate

A supplier produces $q>0$ components per batch, and an assembly line consumes $k\geq 0$ components and delivers $y>0$ acceptable assemblies per batch. Let $u, v\in\mathbb R^e$ be their **separate**, direct inventory vectors per batch, in the same $e$ elementary-flow rows. Put

$$
A=\begin{pmatrix}q&-k\\0&y\end{pmatrix},\qquad f=\begin{pmatrix}0\\1\end{pmatrix},\qquad B=\begin{pmatrix}u&v\end{pmatrix}\in\mathbb R^{e\times 2},\qquad x=A^{-1}f.
$$

Then $qy>0$ and $\det A=qy$, so $\det A$ is a unit; $Ax=f$; $x_0=k/(qy)$ and $x_1=1/y$; the component row balances, $qx_0-kx_1=0$, that is, $qx_0=kx_1$; the assembly row gives $yx_1=1$; and the inventory per delivered assembly is

$$
G=Bx=\frac{k}{qy}u+\frac{1}{y}v,
$$

that is, $G_i=\frac{k}{qy}u_i+\frac{1}{y}v_i$ for every row $i$.

## Sources

- WRI and WBCSD, [*Product Life Cycle Accounting and Reporting Standard* (2011)](https://ghgprotocol.org/sites/default/files/standards/Product-Life-Cycle-Accounting-Reporting-Standard_041613.pdf), §6.3.3, “Defining the unit of analysis for intermediate products”: when the final product's function is unknown, use the reference flow.
- T. Schaubroeck, [“A more basic modeling framework for life cycle methods to cover non-linear, dynamic, and integrated effects” (2022)](https://doi.org/10.3389/frsus.2022.957017), Introduction, equation (1) and its explanation of direct and indirect processes. The result here solves the two product rows of that fixed-coefficient model explicitly. The double count is the repeated supplier term in the same sum, not another physical release.
- [*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/), “Terminology” (cradle-to-gate versus gate-to-gate) and “Step 2: Life Cycle Inventory”. For the related cancellation of transfer rates in a stock balance, see the [finite flowsheet balance](../species-balance-of-a-finite-flowsheet/species-balance.md).

