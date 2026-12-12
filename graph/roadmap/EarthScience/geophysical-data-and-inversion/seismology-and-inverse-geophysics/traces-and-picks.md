# From a seismogram to a row of travel times

A seismogram is a trace of ground motion over time. A travel-time table is a selection from such traces: one elapsed time per identified arrival. The first can show a large late pulse even when the quantity in the table is the onset of a much smaller early pulse.

## Predict a trace

Fix a source location and time history, initial and boundary conditions, and a reference frame. Let $m$ specify the elastic properties and density, and let $u_m(x,t)$ be the predicted displacement field. An ideal velocity trace at a receiver $r$ oriented along the unit vector $e$ is the time series $t\mapsto e\cdot\partial_t u_m(r,t)$. This **observation operator** says which component of which field to compare with data. The receiver samples local motion; it does not follow a rock particle from the source to the station. A measured trace also depends on instrument response and noise.

For a published example, compare the three velocity components at a single receiver in [*Reduced-order modelling for complex three-dimensional seismic wave propagation*, Fig. 7](https://academic.oup.com/gji/article/241/1/526/7998940). These are synthetic waveforms. The three components describe the same event at the same receiver, not three independent paths through the Earth. Conversely, two different source–receiver pairs can yield similar travel-time information.

## Predict a table

Select a phase, for instance a direct P arrival, and a source–receiver pair. A **pick** assigns a time to that arrival on a trace. Subtract the known source origin time from the picked clock time to obtain elapsed travel time. Keep the phase and the pair with the number. One pick no longer records the amplitude, polarity or later arrivals visible in the trace. Mislabeling an S arrival as P is not the same error as timing the right P onset slightly late.

For the same phase, let $s_j=1/v_j>0$ be constant in cell $j$. Prescribe the ray for each pair, and let $A_{ij}$ be the total length of ray $i$ in cell $j$. Adding [segment times](../../solid-earth-geophysics/seismic-travel-times-and-snell-s-law/travel-time-segment.md) gives the **travel-time observation operator**

$$
F_A(s)_i=\sum_j A_{ij}s_j.
$$

A row is one ray's sampling of the cells; a column shows which rays sample one cell. Length in km times slowness in s/km gives time in s. This forward map predicts a table from a model. The inverse question runs the other way: **which positive slownesses fit the table, and how far would the fit move if a pick changed?** A good fit alone answers neither question.

Holding the paths fixed makes the map linear in slowness. Actual refracted paths can bend when the speed changes; finding them again is a different forward problem. The ray table also omits finite-wavelength waveform information. Compare [the exact ambiguity of a fixed ray matrix](../null-space-in-travel-time-tomography/travel-time-same-iff-nullspace.md) before turning to the [second-ray capstone](two-ray-time-sensitivity.md).

## Sources

- [Geophysics for Practicing Geoscientists, “Travel times”](https://gpg.geosci.xyz/content/seismic/traveltimes.html), opening two-layer example and time–offset record: several arrivals at the same receiver and the distinction between a trace and a travel-time curve.
- MIT 12.510, [“Seismic tomography”](https://ocw.mit.edu/courses/12-510-introduction-to-seismology-spring-2010/fab60f6cccd8c250bb8c5e897aa838b6_lec7.pdf), “Recall Geometric Ray Theory,” “Eikonal Equation” and “Imaging the earth with seismic data”: high-frequency approximation, velocity-dependent rays, phase picks and predicted travel-time curves.
- KAUST, [*Straight Ray Tomography Example*](https://csim.kaust.edu.sa/files/SeismicInversion/Chapter.Tomo/lab.tomo1/lab1.html), Objective and Background: the equation linking slownesses to times for prescribed straight paths. For the sum over a piecewise-straight path, see “Refracted ray in a two layered-earth” in the *Travel times* reading above.
