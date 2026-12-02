# Mean arterial pressure

Let the real-valued arterial blood pressure $p(t)$ (in mmHg) be continuous and periodic with cardiac period $T > 0$.
Its systolic and diastolic pressures are $\mathrm{SBP} = \max_{0 \le t \le T} p(t)$ and $\mathrm{DBP} = \min_{0 \le t \le T} p(t)$, its
pulse pressure is $\mathrm{PP} = \mathrm{SBP} - \mathrm{DBP}$, and its **mean arterial pressure** is the time average

$$\mathrm{MAP} = \frac{1}{T} \int_0^T p(t)\,dt.$$

The page defines $\mathrm{MAP}$ as this average; it follows that $\mathrm{DBP} \le \mathrm{MAP} \le \mathrm{SBP}$.

The source gives the approximation $\mathrm{MAP} \approx \mathrm{DBP} + \mathrm{PP}/3$ (for $120/80$ mmHg, about
$93$ mmHg). It is not an identity, since the time average
depends on the shape of the waveform and not only on its extremes, and it is not part of this definition.

## Depends on

## Proof depends on

## Sources

- J. G. Betts et al., *Anatomy and Physiology 2e*, OpenStax, 2022: Section 20.2, Blood Flow, Blood Pressure, and Resistance, "Systemic Blood Pressure", "Pulse Pressure" and "Mean Arterial Pressure" (MAP as the average arterial pressure, complicated to measure directly; the approximation DBP + (SBP − DBP)/3 and the 120/80 example), <https://openstax.org/books/anatomy-and-physiology-2e/pages/20-2-blood-flow-blood-pressure-and-resistance>.
