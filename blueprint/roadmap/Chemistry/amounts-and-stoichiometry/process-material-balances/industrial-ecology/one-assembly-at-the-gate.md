# One assembly at the factory gate

A supplier produces $q>0$ components per batch. An assembly line consumes $k\geq 0$ components and delivers $y>0$ acceptable assemblies per batch. Let $u$ and $v$ be their **separate**, direct inventory vectors per batch, in the same elementary-flow rows. Under proportional scaling the inventory per delivered assembly is

$$
G=\frac{k}{qy}u+\frac{1}{y}v.
$$

This is a cradle-to-gate model only if the chosen supplier and assembly accounts together cover all included activities from extraction to the gate. Here those activities are partitioned between two nonoverlapping process groups. The only intergroup product is the component; no component is purchased outside the system, exported, lost in transfer or accumulated. There are no co-products. The supplier makes no final assemblies, and the line makes no components. The downstream function is unspecified. The unit of analysis here is one intermediate assembly meeting the specification, delivered at the gate: a reference flow, not a claim about downstream service. Use and disposal are outside this inventory.

## Derive the scale before adding the exchanges

Write $a$ and $b$ for supplier and assembly batches. Delivering one assembly gives $yb=1$. Net component delivery is zero, so $qa-kb=0$. Thus $b=1/y$, $a=k/(qy)$ and the direct inventory, the elementary exchanges $g=Bx$ of the activity vector $x$ ([Direct exchanges and the activity vector](direct-process-inventory.md), item 2), is $au+bv$. In the component row the positive output $qa$ cancels the input $-kb$; the supplier's withdrawals and emissions do **not** cancel. Fractional batches describe an average in this proportional model, not a schedule for a discrete factory. At $k=0$ there is no supplier contribution; at $y=0$ no activity can meet the demand.

## An illustrative ledger

The entries below are invented for the exercise, not measurements or emission factors. The water row is withdrawal, not net consumption. Each environmental entry belongs to one group only.

| Row (per batch) | Supplier | Assembly line |
|---|---:|---:|
| Components (items, output minus input) | +4 | −6 |
| Acceptable assemblies (items, output minus input) | 0 | +3 |
| Fossil CO₂ released to air (kg) | 8 | 3 |
| Freshwater withdrawn (L) | 40 | 9 |

Scale the columns by one half and one third. The component row reads $2-2=0$ and the assembly row reads $0+1=1$. The inventory is **5 kg fossil CO₂ released and 23 L freshwater withdrawn per delivered assembly**: the supplier contributes $(4,20)$ and the line $(1,3)$, in that order of units.

## Where double counting enters

Now suppose the assembly dataset is labelled *inclusive, cradle to gate*, covers exactly the same supplier activities, and already reports $(5,23)$ per delivered assembly. The supplier accounts for $(2,10)$ per component and two components go into each delivered assembly. Adding their $(4,20)$ to the inclusive total gives $(9,43)$, overstating the inventory by exactly $(4,20)$. Use either the inclusive total alone or the supplier contribution plus the **direct** assembly contribution. If an external component purchase or an unmodelled loss appears, rewrite the component balance; do not force the two entries to cancel.

## Sources

- WRI and WBCSD, [*Product Life Cycle Accounting and Reporting Standard* (2011)](https://ghgprotocol.org/sites/default/files/standards/Product-Life-Cycle-Accounting-Reporting-Standard_041613.pdf), §6.3.3, “Defining the unit of analysis for intermediate products”: when the final product's function is unknown, use the reference flow.
- T. Schaubroeck, [“A more basic modeling framework for life cycle methods to cover non-linear, dynamic, and integrated effects” (2022)](https://doi.org/10.3389/frsus.2022.957017), Introduction, equation (1) and its explanation of direct and indirect processes. The result here solves the two product rows of that fixed-coefficient model explicitly. The double count is the repeated supplier term in the same sum, not another physical release.
- [*Foundations of Chemical and Biological Engineering I*, “Life Cycle Assessment”](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/), “Terminology” (cradle-to-gate versus gate-to-gate) and “Step 2: Life Cycle Inventory”. For the related cancellation of transfer rates in a stock balance, see the [finite flowsheet balance](../species-balance-of-a-finite-flowsheet/species-balance.md).

## Depends on

- [Direct exchanges and the activity vector](direct-process-inventory.md)

## Proof depends on

- [Direct exchanges and the activity vector](direct-process-inventory.md)
