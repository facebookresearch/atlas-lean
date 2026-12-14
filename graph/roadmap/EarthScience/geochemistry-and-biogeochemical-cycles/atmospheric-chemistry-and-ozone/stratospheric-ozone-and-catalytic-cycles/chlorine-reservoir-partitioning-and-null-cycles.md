# Stratospheric chlorine reservoir partitioning and the ClO–NO null cycle

Coupling active chlorine $\mathrm{ClO_x} = \mathrm{Cl} + \mathrm{ClO}$ to the reservoirs $\mathrm{HCl}$ and $\mathrm{ClONO_2}$ fixes the steady active fraction of inorganic chlorine $\mathrm{Cl_y}$, and the odd-oxygen loss through the $\mathrm{ClO} + \mathrm{O}$ cycle strictly decreases as $\mathrm{NO_2}$, which locks $\mathrm{ClO}$ into $\mathrm{ClONO_2}$, increases.

**Setting.** Let $[\mathrm{Cl_y}] = [\mathrm{Cl}] + [\mathrm{ClO}] + [\mathrm{HCl}] + [\mathrm{ClONO_2}] > 0$ and consider the gas-phase reactions

$$
\begin{aligned}
&\mathrm{Cl} + \mathrm{O_3} \xrightarrow{k_1} \mathrm{ClO} + \mathrm{O_2}, \qquad \mathrm{ClO} + \mathrm{O} \xrightarrow{k_2} \mathrm{Cl} + \mathrm{O_2}, \qquad \mathrm{ClO} + \mathrm{NO} \xrightarrow{k_3} \mathrm{Cl} + \mathrm{NO_2}, \\
&\mathrm{Cl} + \mathrm{CH_4} \xrightarrow{k_4} \mathrm{HCl} + \mathrm{CH_3}, \qquad \mathrm{OH} + \mathrm{HCl} \xrightarrow{k_5} \mathrm{Cl} + \mathrm{H_2O}, \\
&\mathrm{ClO} + \mathrm{NO_2} + M \xrightarrow{k_6} \mathrm{ClONO_2} + M, \qquad \mathrm{ClONO_2} + h\nu \xrightarrow{J_7} \mathrm{Cl} + \mathrm{NO_3},
\end{aligned}
$$

with all coefficients positive and given positive concentrations of $\mathrm{O_3}$, $\mathrm{O}$, $\mathrm{NO}$, $\mathrm{NO_2}$, $\mathrm{CH_4}$, $\mathrm{OH}$ and $M$. Assume steady state of $\mathrm{ClO}$, $\mathrm{HCl}$ and $\mathrm{ClONO_2}$ (and hence of $\mathrm{Cl}$, since $[\mathrm{Cl_y}]$ is conserved), and set

$$
\rho = \frac{k_2[\mathrm{O}] + k_3[\mathrm{NO}] + k_6[M][\mathrm{NO_2}]}{k_1[\mathrm{O_3}]}, \qquad a = \frac{k_4[\mathrm{CH_4}]}{k_5[\mathrm{OH}]}, \qquad b = \frac{k_6[M]}{J_7}.
$$

Heterogeneous chemistry on aerosols and polar stratospheric clouds is excluded.

**Theorem.** At steady state $[\mathrm{Cl}] = \rho[\mathrm{ClO}]$, $[\mathrm{HCl}] = a\rho[\mathrm{ClO}]$ and $[\mathrm{ClONO_2}] = b[\mathrm{NO_2}][\mathrm{ClO}]$, so the active fraction and the odd-oxygen loss rate of the $\mathrm{ClO} + \mathrm{O}$ cycle are

$$
\frac{[\mathrm{ClO_x}]}{[\mathrm{Cl_y}]} = \frac{1 + \rho}{1 + \rho + a\rho + b[\mathrm{NO_2}]}, \qquad L_{\mathrm{Cl}} = 2k_2[\mathrm{ClO}][\mathrm{O}] = \frac{2k_2[\mathrm{O}]\,[\mathrm{Cl_y}]}{1 + (1 + a)\rho + b[\mathrm{NO_2}]}.
$$

At fixed $[\mathrm{Cl_y}]$ and fixed other concentrations, both are strictly decreasing in $[\mathrm{NO_2}]$; and if $[\mathrm{NO}]$ and $[\mathrm{NO_2}]$ increase together, $L_{\mathrm{Cl}}$ is still strictly decreasing.

*Proof.* $\mathrm{ClO}$ is produced only by $\mathrm{Cl} + \mathrm{O_3}$ and lost by reaction with $\mathrm{O}$, $\mathrm{NO}$ and $\mathrm{NO_2}$, so its steady state $k_1[\mathrm{Cl}][\mathrm{O_3}] = (k_2[\mathrm{O}] + k_3[\mathrm{NO}] + k_6[M][\mathrm{NO_2}])[\mathrm{ClO}]$ gives $[\mathrm{Cl}] = \rho[\mathrm{ClO}]$. The $\mathrm{HCl}$ budget $k_4[\mathrm{CH_4}][\mathrm{Cl}] = k_5[\mathrm{OH}][\mathrm{HCl}]$ and the $\mathrm{ClONO_2}$ budget $k_6[M][\mathrm{ClO}][\mathrm{NO_2}] = J_7[\mathrm{ClONO_2}]$ give the reservoirs. Summing the four members gives $[\mathrm{Cl_y}] = [\mathrm{ClO}]\,(1 + \rho + a\rho + b[\mathrm{NO_2}])$, which yields both formulas. Write $\rho = \rho_0 + d[\mathrm{NO_2}]$ with $d = k_6[M]/(k_1[\mathrm{O_3}]) > 0$ and $\rho_0$ independent of $[\mathrm{NO_2}]$; the derivative of the active fraction in $[\mathrm{NO_2}]$ has the sign of $-ad - b(1 + \rho_0) < 0$. The denominator of $L_{\mathrm{Cl}}$ is strictly increasing in $[\mathrm{NO_2}]$ and nondecreasing in $[\mathrm{NO}]$, through $\rho$ and $b[\mathrm{NO_2}]$.

The sequence $\mathrm{Cl} + \mathrm{O_3} \to \mathrm{ClO} + \mathrm{O_2}$, $\mathrm{ClO} + \mathrm{NO} \to \mathrm{Cl} + \mathrm{NO_2}$, $\mathrm{NO_2} + h\nu \to \mathrm{NO} + \mathrm{O}$, $\mathrm{O} + \mathrm{O_2} + M \to \mathrm{O_3} + M$ is a null cycle: it has no net effect on odd oxygen, yet by raising $\rho$ it shifts chlorine from $\mathrm{ClO}$ toward $\mathrm{Cl}$ and $\mathrm{HCl}$. $L_{\mathrm{Cl}}$ is the loss through the $\mathrm{ClO} + \mathrm{O}$ cycle only, not all chlorine-related ozone chemistry. Outside polar winter, most stratospheric chlorine sits in $\mathrm{HCl}$ and $\mathrm{ClONO_2}$, so only a small active fraction drives midlatitude ozone loss, and $\mathrm{NO_x}$, itself an ozone-destroying catalyst, partly protects ozone by holding chlorine inactive.

## Depends on

- [Catalytic odd-oxygen destruction cycles and chain length](catalytic-ozone-destruction-cycles-and-chain-length.md)
- [Stratospheric NOx and HOx radical partitioning ratios](stratospheric-nox-and-hox-ozone-loss-partitioning.md)

## Proof depends on

- [Catalytic odd-oxygen destruction cycles and chain length](catalytic-ozone-destruction-cycles-and-chain-length.md)

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 10.2.3; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
- J. H. Seinfeld and S. N. Pandis, Atmospheric Chemistry and Physics, 3rd ed., Wiley (2016), Sections 5.4.1 and 5.5
