# Industrial ecology and life-cycle assessment

A material balance tells you where a stream went. A product inventory asks a different question: how much crossed the boundary of the whole supply system to deliver a specified service? Start with algebra, units and a process diagram. Keep the product flows, environmental exchanges and impact indicators on separate lines.

## Reading path

**Draw the boundary.** On a two-box process diagram, label feed, product, waste and stock change over one common period. Use the [finite flowsheet balance](../species-balance-of-a-finite-flowsheet/species-balance.md) to see why a transfer between boxes is not another external input. On the energy ledger distinguish power from energy: a steady 2 kW draw over 3 hours uses 6 kWh, even if no good product leaves. Compare the [production and idle-energy account](../processed-amount-and-idle-energy-of-a-production-sequence.md). A meter reading is not an upstream emissions factor.

**Choose what the systems deliver.** Start with the service, then find how much product supplies it. Hand in the service specification, reference flow and exclusions for each alternative.

- [Functional unit and reference flow](functional-unit-and-reference-flow.md)

**Build the process inventory.** Distinguish an intermediate product from an elementary flow. The [Leontief balance equation](../../../../Economics/general-equilibrium/leontief-input-output-model/is-gross-output-iff.md) supplies a related gross/net distinction; it does not choose the service or supply emissions data.

- [Direct exchanges and the activity vector](direct-process-inventory.md)

**Work the two-process example.** Scale the supplier and the assembly line, cross out the internal product row and reconcile the direct and inclusive accounts. Submit both the correct total and the excess from the deliberately wrong calculation.

- [One assembly at the factory gate](one-assembly-at-the-gate.md)

**Compare products, not just totals.** Test whether an apparent advantage survives another defensible allocation, then use the same test in the comparative project.

- [Sharing a process between products](shared-process-allocation.md)

## Comparative product-system project

Compare two designs that each deliver the *same* specified service. Turn in two process diagrams, the reference flows, and a table of direct exchanges with units, provenance and any cutoffs. Identify co-products before assigning a burden. Show how a second allocation basis or a common expansion of the boundary changes the comparison; do not add a substitution credit without naming the displaced product and giving evidence for displacement. Report at least one conclusion that the data cannot support.

For a published practice input, use the shopping-bag table in *Foundations of Chemical and Biological Engineering I*, [“Life Cycle Assessment”, Step 1](https://pressbooks.bccampus.ca/chbe220/chapter/life-cycle-assessment/). Check the single-use plastic entry: 520 bags/year at 7 g/bag gives 3,640 g/year. This is a reference quantity, not a climate score. Repeat for another bag type under the table's capacity and reuse assumptions; identify which observation would test the assumed number of uses. Steps 2–4 of the same chapter distinguish the inventory, impact categories and interpretation. A single nominal footprint is not a complete environmental comparison.

## Why this order

- [University of Michigan, CEE 265, Sustainable Engineering Principles](https://bulletin.engin.umich.edu/courses/cee): emissions and resource consumption are taught with mass and energy balances, resource recovery and life-cycle assessment. This motivates starting with the boundary and its ledgers.
- [North Carolina State University, SMT 200 and SMT 310](https://catalog.ncsu.edu/course-descriptions/smt/): SMT 200 introduces life-cycle analysis for building materials; SMT 310 studies industrial ecology, environmental supply chains and manufacturing loops. This motivates moving from a single process to linked processes.
- [ETH Zürich, 529-0580-00L, spring 2025](https://vorlesungen.ethz.ch/Vorlesungsverzeichnis/lerneinheit.view?semkez=2025S&ansicht=ALLE&lerneinheitId=187291&lang=en): the bachelor's examination listing covers cradle-to-grave footprints of chemical products, including carbon, human health and ecosystems. This motivates asking what a gate-only comparison omits.

The sequence and project are a synthesis, not any one university's syllabus. For a contrasting boundary, the [agricultural water-budget exercise](../../../../EarthScience/hydrology-and-surface-processes/part-01/agricultural-water-and-nutrient-budgets/weekly-water-budget-capstone.md) follows a stock over a week rather than a supply chain per delivered unit.
