# Chapman pure-oxygen mechanism and odd-oxygen family

The Chapman mechanism is the four-reaction, oxygen-only model of stratospheric ozone (photolysis of $\mathrm{O_2}$ and $\mathrm{O_3}$, three-body ozone formation, $\mathrm{O} + \mathrm{O_3}$ recombination); its odd-oxygen family $[\mathrm{O_x}] = [\mathrm{O}] + [\mathrm{O_3}]$ obeys $d[\mathrm{O_x}]/dt = 2J_2[\mathrm{O_2}] - 2k_4[\mathrm{O}][\mathrm{O_3}]$.

**Definition.** The *Chapman mechanism* is the reaction set

$$
\begin{aligned}
&(\mathrm{R1}) \quad \mathrm{O_2} + h\nu \xrightarrow{J_2} 2\,\mathrm{O} \quad (\lambda < 242\,\mathrm{nm}), \\
&(\mathrm{R2}) \quad \mathrm{O} + \mathrm{O_2} + M \xrightarrow{k_2} \mathrm{O_3} + M, \\
&(\mathrm{R3}) \quad \mathrm{O_3} + h\nu \xrightarrow{J_3} \mathrm{O_2} + \mathrm{O}, \\
&(\mathrm{R4}) \quad \mathrm{O} + \mathrm{O_3} \xrightarrow{k_4} 2\,\mathrm{O_2},
\end{aligned}
$$

with photolysis frequencies $J_2, J_3 \ge 0$ (set by the local actinic flux), a termolecular coefficient $k_2 > 0$ (the low-pressure limit of an association reaction), and a bimolecular coefficient $k_4 > 0$, all at fixed temperature. Here $[M] > 0$ is the air number density and $[\mathrm{O_2}] = 0.21[M]$ is treated as a fixed reservoir that the mechanism does not deplete. Every oxygen atom is counted as ground-state $\mathrm{O}$, which presumes that any excited $\mathrm{O}(^1\mathrm{D})$ produced by photolysis is quenched to the ground state much faster than it reacts. The *Chapman rate equations* for atomic oxygen and ozone are

$$
\begin{aligned}
\frac{d[\mathrm{O}]}{dt} &= 2J_2[\mathrm{O_2}] - k_2[\mathrm{O}][\mathrm{O_2}][M] + J_3[\mathrm{O_3}] - k_4[\mathrm{O}][\mathrm{O_3}], \\
\frac{d[\mathrm{O_3}]}{dt} &= k_2[\mathrm{O}][\mathrm{O_2}][M] - J_3[\mathrm{O_3}] - k_4[\mathrm{O}][\mathrm{O_3}].
\end{aligned}
$$

The *odd-oxygen family* is $[\mathrm{O_x}] = [\mathrm{O}] + [\mathrm{O_3}]$. Adding the two rate equations gives

$$
\frac{d[\mathrm{O_x}]}{dt} = 2J_2[\mathrm{O_2}] - 2k_4[\mathrm{O}][\mathrm{O_3}],
$$

because R2 and R3 only convert one odd-oxygen species into the other. R1 is the source of odd oxygen (two atoms per photon absorbed) and R4 its sink (two per reaction), while the fast pair R2–R3 interconverts $\mathrm{O}$ and $\mathrm{O_3}$ on a time scale of seconds to minutes in the stratosphere, much faster than the odd-oxygen source and sink. This separation of time scales is why chemists budget the family $\mathrm{O_x}$ rather than ozone alone; absorption of ultraviolet light by R3 without loss of odd oxygen is also how ozone heats the stratosphere.

The mechanism contains no hydrogen, nitrogen or halogen species, and it overestimates observed stratospheric ozone; the missing odd-oxygen sinks are the catalytic cycles.

## Depends on

- [Actinic flux and first-order atmospheric photolysis rate coefficient](../atmospheric-composition-and-lifetimes/actinic-flux-and-photolysis-rate-coefficient.md)
- [Lindemann–Hinshelwood termolecular association rate law in the atmosphere](../atmospheric-composition-and-lifetimes/lindemann-hinshelwood-termolecular-atmospheric-rate-law.md)

## Proof depends on

None.

## Sources

- S. Chapman, A theory of upper-atmospheric ozone, Mem. Roy. Meteor. Soc. 3(26) (1930), 103–125
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 10.1.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
