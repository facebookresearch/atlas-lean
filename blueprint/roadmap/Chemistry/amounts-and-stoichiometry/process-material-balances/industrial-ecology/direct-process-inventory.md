# Direct exchanges and the activity vector

For a finite product system, a process column lists the net products and the direct environmental exchanges of one reference activity, such as one batch. A component bought from another process is a product input. Water withdrawn from the environment or fossil carbon dioxide released to air is an elementary exchange. The two lists answer different questions.

Let $A_{ij}$ be the signed amount of product $i$ in one reference activity of process $j$, output positive and input negative. Let $B_{ej}$ be the direct amount of elementary exchange $e$ in that activity. Give each row its own unit, compartment and direction; here a named withdrawal or release is recorded as a positive magnitude. For a nonnegative activity vector $x$ meeting the [reference demand](functional-unit-and-reference-flow.md) $f$, the fixed-coefficient inventory $g$ is defined by

$$
Ax=f,\qquad g=Bx,\qquad g_e=\sum_j B_{ej}x_j.
$$

For one reference product with required amount $r$, its row of $f$ contains $r$ and the other product rows are zero. Each external exchange must be counted once. A zero entry in $f$ means zero **net delivery** of that product, not zero internal throughput. The definition needs a feasible $x$; it does not assert existence or uniqueness for arbitrary $A$ and $f$. If two activity vectors satisfy demand, their environmental inventories need not agree. Never sum kilograms of one substance and litres of another into a purported impact.

## Read a column

Use separate rows for a product, a withdrawal and an emission. Label every dataset direct (this process only) or inclusive (this process and some suppliers). Only disjoint process contributions belong in the sum. An aggregated supplier can serve as one column if its boundary is declared and its constituent processes are not counted again.

## Sources

- T. Schaubroeck, [“A more basic modeling framework for life cycle methods to cover non-linear, dynamic, and integrated effects” (2022)](https://doi.org/10.3389/frsus.2022.957017), Introduction, equation (1) and the following paragraph. Its technology and intervention matrices give $x=A^{-1}f$ and $g=Bx$ in the invertible case. The equations above define the inventory for a supplied feasible activity vector, without taking an inverse. Its characterization matrix acts on the resulting inventory; it is not needed to calculate the inventory itself.
- [*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/), “Terminology” and “Step 2: Life Cycle Inventory”, on the boundary, material inputs and environmental releases.

## Depends on

- [Functional unit and reference flow](functional-unit-and-reference-flow.md)

## Proof depends on

None.
