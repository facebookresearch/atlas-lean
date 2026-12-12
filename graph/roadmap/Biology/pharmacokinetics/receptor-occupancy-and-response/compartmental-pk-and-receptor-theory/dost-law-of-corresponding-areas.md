# Dost's law of corresponding areas

Dost's law of corresponding areas: for a drug-free start, linear kinetics and elimination only from the sampled compartment, the area under the plasma curve equals absorbed dose over clearance for any route, so bioavailability is a ratio of dose-normalized areas.

Let drug disposition be a linear time-invariant compartmental system, initially drug-free, in which elimination occurs only from the central (sampled) compartment at rate $\mathrm{CL}\,C(t)$, with clearance $\mathrm{CL}>0$, and in which all compartment amounts tend to $0$ as $t\to\infty$. Let a dose $D>0$ be given by any route, so that a nonnegative integrable input of total amount $FD$, $0\le F\le1$, enters the system, into any compartment and with any time course.

**Theorem (Dost, 1953).** Under the hypotheses above

$$
\int_0^\infty C(t)\,dt=\frac{F\,D}{\mathrm{CL}} ,
$$

independently of the input profile and of the number of peripheral compartments. Hence, if an intravenous dose $D_{\mathrm{iv}}$ ($F=1$) and an extravascular dose $D_{\mathrm{ev}}$ are given on occasions with the same clearance, $F=\bigl(\mathrm{AUC}_{\mathrm{ev}}/D_{\mathrm{ev}}\bigr)/\bigl(\mathrm{AUC}_{\mathrm{iv}}/D_{\mathrm{iv}}\bigr)$.

## Depends on

None.

## Proof depends on

- [Two-compartment mass budget](../../two-compartment-pharmacokinetics/two-compartment-budget.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Linear time-invariant compartmental system starting drug-free, with elimination only from the sampled central compartment and arbitrary input profile
2. Integration of the total mass balance over the whole time axis using decay of all compartment amounts
3. Area identity for every input route and the bioavailability ratio formula at unchanged clearance

## Sources

- [F. H. Dost, Der Blutspiegel: Kinetik der Konzentrationsablaeufe in der Kreislauffluessigkeit, Thieme, Leipzig (1953); exposition in J. G. Wagner, *History of pharmacokinetics*, Pharmacol. Ther. 12 (1981), 537-562](https://doi.org/10.1016/0163-7258(81)90097-8)
