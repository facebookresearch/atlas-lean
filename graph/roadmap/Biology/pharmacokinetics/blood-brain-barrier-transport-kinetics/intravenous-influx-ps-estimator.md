# Intravenous influx PS estimator

An intravenous uptake experiment estimates the influx permeability–surface area product from brain distribution volumes, terminal plasma concentration and plasma exposure. Subtracting the vascular-marker volume distinguishes measured brain uptake from drug remaining in brain plasma.

Let $T>0$ be the time from injection to sampling. Let $C_p:\mathbb R\to\mathbb R$ be the measured plasma concentration of the test molecule, nonnegative and integrable on $[0,T]$, with $C_p(T)>0$. Assume its plasma exposure is positive:

$$A=\int_0^T C_p(t)\,dt>0.$$

Let $c_{\mathrm{pv}}>0$ be the measured terminal plasma concentration of a co-injected plasma-volume marker. Let $q_{\mathrm{test}},q_{\mathrm{pv}}\geq 0$ be the measured brain amounts per tissue mass of the test molecule and marker at time $T$. Define their measured volumes of distribution by

$$V_{D,\mathrm{test}}=\frac{q_{\mathrm{test}}}{C_p(T)},
\qquad V_{D,\mathrm{pv}}=\frac{q_{\mathrm{pv}}}{c_{\mathrm{pv}}}.$$

Within each ratio the amount units agree. The two nonnegative volumes use the same volume-per-tissue-mass units.

Define the intravenous influx PS estimate by

$$\widehat{PS}_{\mathrm{influx}}
=\frac{(V_{D,\mathrm{test}}-V_{D,\mathrm{pv}})C_p(T)}{A}.$$

The estimate has volume-per-tissue-mass-per-time units. It is a real-valued measurement formula: a negative volume difference is not silently replaced by zero. Its domain excludes zero plasma exposure.

## Depends on

None.

## Proof depends on

None.

## Experimental interpretation

The source interprets Equation (7) as an influx PS measurement subject to four caveats: the measurement period has minimal back-efflux; the brain plasma volume is measured and subtracted; brain radioactivity from peripheral degradation products is excluded; and the plasma area under the concentration-time curve is measured. These conditions concern the experiment, not the definition of the displayed estimator.

Under the experimental assumptions above, Pardridge interprets equal measured volumes as evidence against passage across the barrier (§11.4.4, Eq. 7 and discussion following Fig. 21). That experimental inference uses the conditions above. From the quotient definition alone, a zero estimate means only that the corrected distribution-volume difference is zero; it does not establish absence of transport during the measurement period. The estimate is distinct from a steady-state unbound concentration ratio.

## Sources

- W. M. Pardridge, "A historical review of brain drug delivery", *Pharmaceutics* 14(6) (2022) 1283, Section 11.4.4 ("Intravenous Injection Methods"), Equation (7) and its four measurement caveats, <https://doi.org/10.3390/pharmaceutics14061283> (PMC9229021).
