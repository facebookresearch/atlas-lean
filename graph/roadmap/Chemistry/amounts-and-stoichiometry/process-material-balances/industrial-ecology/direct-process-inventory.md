# Direct exchanges and the activity vector

Let $n$ and $e$ be natural numbers, let $A$ be a real $n \times n$ matrix whose determinant is a unit, let $B$ be a real $e \times n$ matrix and let $f \in \mathbb{R}^n$. Write $x = A^{-1} f$. Then:

1. $A x = f$, and every $y \in \mathbb{R}^n$ with $A y = f$ equals $x$;
2. $B x = (B A^{-1}) f$, and for each index $k$ the $k$-th entry of $B x$ is $\sum_j B_{kj} x_j$;
3. for each $r \in \mathbb{R}$ and each index $i_0$, the vector $d$ with $d_{i_0} = r$ and $d_i = 0$ for $i \ne i_0$ satisfies $A (A^{-1} d) = d$.

## Remarks

The source's claims beyond the statement above. Schaubroeck (2022), Introduction, on the inverse model $h = QBA^{-1}f$ of its equation (1): "B is the intervention matrix (m × o) where elements represent the elementary flow amount of m types for the amounts of the o processes/products, A is the technology matrix (o × o) that covers the amount of products/processes linked with other processes/products, and f as the vector (o × 1) that covers the product/process amounts related with the object of study" (italics not reproduced).

## Sources

- T. Schaubroeck, [“A more basic modeling framework for life cycle methods to cover non-linear, dynamic, and integrated effects” (2022)](https://doi.org/10.3389/frsus.2022.957017), Introduction, equation (1) and the following paragraph, restating the linear inverse model of Heijungs and Suh.
- [*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/), “Terminology” and “Step 2: Life Cycle Inventory”, on the boundary, material inputs and environmental releases.
