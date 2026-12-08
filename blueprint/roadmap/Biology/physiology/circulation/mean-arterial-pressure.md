# Mean arterial pressure

Model the pressure trace over a cardiac cycle by a continuous periodic function $p(t)$ in mmHg, with period $T>0$. The systolic and diastolic pressures in this model are the maximum and minimum over one cycle. **Mean arterial pressure** is the time average over one cycle, as in Tien et al.:

$$
\mathrm{MAP}=\frac{1}{T}\int_0^T p(t)\,dt.
$$

## Remarks

**The source's claims beyond the statement above.** Betts et al., *Anatomy and Physiology 2e*, Section 20.2, "Mean Arterial Pressure": "Although complicated to measure directly and complicated to calculate, MAP can be approximated by adding the diastolic pressure to one-third of the pulse pressure or systolic pressure minus the diastolic pressure" and "In Figure 20.10, this value is approximately 80 + (120 − 80) / 3, or 93.33."

## Expansion

The time mean lies between the minimum $\mathrm{DBP}$ and the maximum $\mathrm{SBP}$. OpenStax gives the approximation $\mathrm{DBP}+\mathrm{PP}/3$, where the pulse pressure is $\mathrm{PP}=\mathrm{SBP}-\mathrm{DBP}$. At $120/80$ mmHg the approximation is about $93$ mmHg. It is not an identity: traces with the same extrema can spend different fractions of the cycle at higher pressures.

## Sources

- L. Y. H. Tien, W. H. Morgan, S. J. Cringle and D.-Y. Yu, "Optimal Calculation of Mean Pressure From Pulse Pressure", American Journal of Hypertension 36(6) (2023), 297–305, Abstract, "Background", and Introduction, <https://doi.org/10.1093/ajh/hpad026> (PMC10200551).
- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022, Section 20.2, Blood Flow, Blood Pressure, and Resistance, "Mean Arterial Pressure", <https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance>.
