# Reading variation, nondetects and gaps in a shift log

Two different readings need not mean two different exposures. Ask what changed between them: the measurement procedure, the task, the worker or the day. A censored result and a period with no sample answer different questions.

Consider two filters run side by side for the same task and time. Their difference can help assess combined sampling and analytical precision under those conditions. Reweighing the *same* filter instead tests a narrower part of the method. Neither comparison measures how the worker's exposure varies across a shift. To investigate task differences, repeat each task on more than one occasion; to distinguish worker-to-worker from day-to-day variation, keep both worker and day labels and seek repeated days per worker. A comparison of one worker on Monday with another on Tuesday cannot separate the two effects.

Use the [sampling schedule](sampling-coverage.md) to locate each interval and the [calibrated result](calibrated-interval-concentration.md) to interpret its qualifier. Read these three entries differently:

- **2.0 mg/m³, quantified:** an interval estimate with measurement uncertainty, not a statement that every instant had that value.
- **Below a stated reporting limit, sample collected:** preserve the interval, unit and qualifier. For an exercise that explicitly treats the *reported quantity* as nonnegative and censored below $D>0$, the compatible values run from zero to, but not including, $D$. Neither zero nor $D/2$ is observed. An instrument's detection limit by itself is not a hard upper bound on true exposure.
- **Pump off, no sample:** no analytical result or detection limit applies to that time. Any bound on its concentration must come from a separately stated assumption or evidence.

For a quantitative comparison, reuse the [variance of an affine combination](../propagation-of-measurement-uncertainty/measurement-function-variance-affine-com.md). If two finite-variance readings contain the same random calibration offset, their average still contains that offset once. Repeating a reading does not average away a shared error. This is different again from the *range* obtained by varying an unknown interval value: that range is not a confidence interval.

## Depends on

None.

## Proof depends on

None.

## Sources

- [NIOSH Method 0500, Issue 2 (1994), Sampling step 6, Calibration and Quality Control steps 10–11 and Measurement step 12](https://www.cdc.gov/niosh/docs/2003-154/pdfs/0500.pdf): replicate samples, the common weighing method and field remarks.
- [Jin et al. (2011), “Analysis of lognormally distributed exposure data with repeated measures and values below the limit of detection using SAS,” *Annals of Occupational Hygiene* 55(1):97–112, abstract](https://pubmed.ncbi.nlm.nih.gov/21177260/): left censoring, repeated measurements on workers and substitution (such as LOD/2) versus maximum-likelihood treatment.
- [JCGM 100:2008, *Guide to the Expression of Uncertainty in Measurement*, §§5.2.1–5.2.2, equation (13), and §5.2.4](https://www.iso.org/sites/JCGM/GUM/JCGM100/C045315e-html/C045315e_FILES/MAIN_C045315e/05_e.html): correlated inputs; the common-offset example is a linear combination with fixed weights of one half.
