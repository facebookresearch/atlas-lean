# Heat capacity of a solid of identical quantum oscillators

In Einstein's model of a crystal, $3N$ independent quantum oscillators of one frequency $\omega$ have heat capacity $3Nk\,E(\hbar\omega/kT)$ with $E(x)=x^2e^x/(e^x-1)^2$. It increases strictly with $T$, stays below the Dulong–Petit value $3Nk$, tends to it at high temperature and vanishes faster than any power of $T$ as $T\to0$.

Let $N\ge1$ be an integer and $\hbar,k,\omega>0$. Model the solid as $3N$ independent distinguishable oscillators, each with energy levels $(j+\tfrac12\epsilon_0)\hbar\omega$, $j=0,1,2,\dots$, for a fixed $\epsilon_0\in\{0,1\}$ (with or without zero-point energy), in the canonical ensemble at temperature $T>0$. Write $x=\hbar\omega/(kT)$ and $\theta_E=\hbar\omega/k$. The mean energy is

$$U(T)=3N\Big(\frac{\hbar\omega}{e^{x}-1}+\frac{\epsilon_0}{2}\hbar\omega\Big),$$

and the heat capacity $C(T)=dU/dT$ is

$$C(T)=3Nk\,E(x),\qquad E(x)=\frac{x^2e^x}{(e^x-1)^2}=\Big(\frac{x/2}{\sinh(x/2)}\Big)^2 .$$

Then, for all $T>0$:

1. $0<C(T)<3Nk$;
2. $C$ is strictly increasing in $T$;
3. as $T\to\infty$, $C(T)=3Nk\big(1-\tfrac1{12}(\theta_E/T)^2+O(T^{-4})\big)$, so $C(T)\to3Nk$;
4. as $T\to0^+$, $C(T)\big/\big(3Nk\,x^2e^{-x}\big)\to1$; in particular $C(T)/T^m\to0$ for every $m\ge0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Ellgen (Section 22.6) derives $Z$, $U$ and $C$ for this model with zero-point energy ($\epsilon_0=1$), and the high- and low-temperature limits $3Nk$ and $0$. The single-oscillator partition function is a geometric series, $Z=e^{-\epsilon_0x/2}/(1-e^{-x})$, and $U=-3N\,\partial_\beta\ln Z$ with $\beta=1/(kT)$; differentiating in $T$ gives $C$, the zero-point shift dropping out. With $y=x/2$, $E=(y/\sinh y)^2$; since $\sinh y>y$ and $y\mapsto y/\sinh y$ is strictly decreasing on $(0,\infty)$, items 1 and 2 follow because $x$ decreases as $T$ grows. The bounds and asymptotics are calculus consequences of the formula for $C$: the Taylor series $y/\sinh y=1-y^2/6+O(y^4)$ gives item 3, and $E(x)=x^2e^{-x}(1-e^{-x})^{-2}$ gives item 4. The exponential low-temperature decay is the model's known defect: measured lattice heat capacities fall like $T^3$, which the Debye model with a spread of frequencies reproduces (Tong, Section 3.3.1).

## Sources

- A. Einstein, Die Plancksche Theorie der Strahlung und die Theorie der spezifischen Wärme, *Annalen der Physik* 327 (1907) 180–190, [doi:10.1002/andp.19063270110](https://doi.org/10.1002/andp.19063270110). English translation: Planck's Theory of Radiation and the Theory of Specific Heat (1907), in D. K. Buchwald and T. Sauer (eds.), *The Essential Einstein: Scientific Writings*, Princeton University Press (2025) 82–92, [doi:10.1515/9780691272184-008](https://doi.org/10.1515/9780691272184-008).
- P. Ellgen, *Thermodynamics and Chemical Equilibrium*, LibreTexts, [Section 22.6](https://chem.libretexts.org/Bookshelves/Physical_and_Theoretical_Chemistry_Textbook_Maps/Thermodynamics_and_Chemical_Equilibrium_%28Ellgen%29/22%3A_Some_Basic_Applications_of_Statistical_Thermodynamics/22.06%3A_Energy_and_Heat_Capacity_of_the_Einstein_Crystal), "Energy and Heat Capacity of the 'Einstein Crystal'": $Z$, $U$ and $C$.
- D. Tong, *Statistical Physics*, University of Cambridge lecture notes, [online](https://www.damtp.cam.ac.uk/user/tong/statphys.html), Section 3.3.1 (the Debye model and its $T^3$ law).
