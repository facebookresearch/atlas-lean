# Direct exchanges and the activity vector

A supplier and an assembly line both use water. To find their combined withdrawal for one order, first determine how many batches each must run; only then add their withdrawals. Keep product transfers between processes separate from elementary exchanges with the environment.

In the fixed-coefficient model, let $A$ be a square, invertible technology matrix with one row per product and one column per process. Entry $A_{ij}$ is the net quantity of product $i$ per reference activity of process $j$, counting outputs positively and inputs negatively. The intervention matrix $B$ has the same process columns and one row per elementary exchange. For a [reference demand](functional-unit-and-reference-flow.md) vector $f$, the activity vector $x$ and inventory $g$ are

$$
x=A^{-1}f,\qquad g=Bx=BA^{-1}f,\qquad g_e=\sum_j B_{ej}x_j.
$$

The product balance is $Ax=f$. For one reference product with required amount $r$, its row of $f$ contains $r$ and the other product rows are zero. A zero demand for an intermediate product means zero **net delivery**, not zero internal throughput. Each inventory row retains its own unit, compartment and direction: kilograms of fossil CO₂ released to air and litres of freshwater withdrawn remain distinct quantities.

## Read a column

A component acquired from another process is a product input. Water withdrawn from the environment is an elementary exchange. Label each dataset direct (this process only) or inclusive (this process and some suppliers). Only disjoint contributions belong in the sum. An aggregated supplier may serve as one column if its boundary is declared and its constituent processes are not counted again.

## Sources

- T. Schaubroeck, [“A more basic modeling framework for life cycle methods to cover non-linear, dynamic, and integrated effects” (2022)](https://doi.org/10.3389/frsus.2022.957017), Introduction, equation (1) and the following paragraph, restating the linear inverse model of Heijungs and Suh. In $h=QBA^{-1}f$, the product of $B$ with the activity vector is the inventory; $Q$ characterizes that inventory to obtain impact indicators. This is one model of a product system, not a requirement that every LCA use an inverse.
- [*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/), “Terminology” and “Step 2: Life Cycle Inventory”, on the boundary, material inputs and environmental releases.

## Depends on

- [Functional unit and reference flow](functional-unit-and-reference-flow.md)

## Proof depends on

None.
