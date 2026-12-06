# Mean arterial pressure

Model the pressure trace over a cardiac cycle by a continuous periodic function $p(t)$ in mmHg, with period $T>0$. The systolic and diastolic pressures in this model are the maximum and minimum over one cycle. **Mean arterial pressure** gives equal weight to equal time intervals:

$$
\mathrm{MAP}=\frac{1}{T}\int_0^T p(t)\,dt.
$$

## Depends on

## Proof depends on

## Expansion

The time mean lies between the minimum $\mathrm{DBP}$ and the maximum $\mathrm{SBP}$. OpenStax gives the approximation $\mathrm{DBP}+\mathrm{PP}/3$, where the pulse pressure is $\mathrm{PP}=\mathrm{SBP}-\mathrm{DBP}$. At $120/80$ mmHg the approximation is about $93$ mmHg. It is not an identity: traces with the same extrema can spend different fractions of the cycle at higher pressures.

## Sources

- [Factors Regulating Arterial Pressure, Cardiac Output and Peripheral Resistance](http://www.columbia.edu/~kj3/Chapter3.htm), Chapter 3, §3.1.B, “The Mean Arterial Pressure”: equal weighting of time intervals and integration of the pressure trace. Periodicity and continuity specify the model used here.
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 20.2, Blood Flow, Blood Pressure, and Resistance, "Systemic Blood Pressure", "Pulse Pressure" and "Mean Arterial Pressure" (MAP as the average arterial pressure, complicated to measure directly; the approximation DBP + (SBP − DBP)/3 and the 120/80 example), <https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance>.
