# Equivalent sound level across work tasks

A personal noise record uses a different scale from an air concentration. To combine task-level A-weighted equivalent sound pressure levels, average the normalized mean-square pressures over time, then convert the result to decibels.

**Definition.** For one worker's [observation window](worker-task-window.md), take disjoint, consecutive task intervals covering that window. Write $d_i>0$ for their durations and $L_i$ for their finite A-weighted equivalent levels in dB, all measured at the same worker position relative to the ear, with the same reference pressure (20 µPa) and frequency weighting. Let $T=\sum_i d_i$. The dimensionless mean-square pressure ratio on interval $i$ is $10^{L_i/10}$. Thus the equivalent level on the whole window is

$$
L_{A,\mathrm{eq},T}=10\log_{10}\!\left(\frac{\sum_i d_i\,10^{L_i/10}}{T}\right)\ \mathrm{dB}.
$$

For two half-hour tasks at 60 and 70 dB, the ratios are one million and ten million. Their equal-time mean is 5.5 million, or about **67.4 dB**, not 65 dB. What adds is mean-square pressure times duration, not the displayed dB numbers. A peak display is not an interval equivalent level. A missing task is not silence, and this calculation is not a hearing-loss prediction or a noise-dose assessment.

## Depends on

- [A worker, task, instrument and observation window](worker-task-window.md)
- [Weighted mean](../../../Biology/statistical-genetics/mendelian-randomization/weighted-mean.md)

## Proof depends on

None.

## Sources

- [ISO 9612:2009, §3.1, equation (1), A-weighted time-averaged sound pressure level](https://preview.sist.si/sist-preview/27836/720c3c5ef2e9406c9a95d91291d100c0/SIST-EN-ISO-9612-2009.pdf): mean-square pressure ratio, reference and logarithmic scale. The formula here partitions that integral into task intervals.
- [American Industrial Hygiene Association, *Equivalent Sound Pressure Level*, “Formula”](https://www.aiha.org/ih-calculator-app/calcs/equivalent-sound-pressure-level.html): the discrete duration-weighted expression and its variables.
