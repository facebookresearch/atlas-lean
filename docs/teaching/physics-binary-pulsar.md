# Physics: the binary pulsar

This guide follows the first binary pulsar, PSR B1913+16, from the Peters–Mathews radiation formulas to the measured decay of its orbit. The pages separate what is a mathematical consequence of the quadrupole model from what is a measurement with uncertainties.

| Step | Page | Status | What it states |
|---|---|---|---|
| Radiation | [Gravitational radiation from an eccentric Keplerian binary](../../blueprint/roadmap/Physics/physical-cosmology/binary-pulsar-timing/eccentric-binary-gravitational-radiation.md) | still to break down | Given the quadrupole formulas, the orbit-averaged energy and angular-momentum losses of an elliptical orbit, enhanced over the circular case by $f(e) = (1 + \tfrac{73}{24}e^2 + \tfrac{37}{96}e^4)(1 - e^2)^{-7/2}$ and $g(e) = (1 + \tfrac78 e^2)(1 - e^2)^{-2}$. |
| Orbit | [Orbital decay of an eccentric binary](../../blueprint/roadmap/Physics/physical-cosmology/binary-pulsar-timing/orbital-decay-of-an-eccentric-binary.md) | planned | The resulting evolution of semimajor axis, eccentricity and orbital period, circularization along an explicit curve, and the circular limit that recovers the inspiral chirp of the binary black-hole pages. |
| Measurement | [Orbital-period-derivative test of a binary pulsar](../../blueprint/roadmap/Physics/physical-cosmology/binary-pulsar-timing/orbital-period-derivative-test-of-a-binary-pulsar.md) | still to break down | The radiative prediction of the period derivative, the kinematic correction for Galactic acceleration and proper motion, and the ratio of corrected observed to predicted decay, with PSR B1913+16 as the worked example. |

"Still to break down" marks a node whose page names the prerequisite pages a good expansion adds; such nodes are not offered as formalization tasks.

## The numbers for PSR B1913+16

From the published orbital period, eccentricity, periastron advance and Einstein delay, the masses are $1.438$ and $1.390\, M_\odot$, and the quadrupole prediction for the orbital period derivative is $-2.40263 \times 10^{-12}$; a circular orbit with the same masses and period would decay twelve times more slowly. The measured derivative, $-2.423 \times 10^{-12}$, includes an apparent part of $-0.025 \times 10^{-12}$ caused by the different accelerations of the pulsar and the Sun in the Galaxy; removing it leaves $-2.398 \times 10^{-12}$. The published ratio of corrected observed to predicted decay is $0.9983 \pm 0.0016$, and the uncertainty is dominated by the pulsar's distance, which enters the Galactic correction. The page reproduces the prediction and its uncertainty from the timing parameters and explains the small difference that rounding of the tabulated values makes.

The agreement is evidence that the binary loses energy to gravitational radiation at the rate general relativity predicts. It is not a direct detection: no wave from the pulsar is observed at the Earth, and its frequency, about $7 \times 10^{-5}$ Hz, lies far below the bands of ground-based detectors. Direct detection of waves from a merging binary is treated in the [binary black-hole coalescence](../../blueprint/roadmap/Physics/physical-cosmology/binary-black-hole-coalescence/README.md) pages.

## Sources

P. C. Peters and J. Mathews, *Physical Review* 131 (1963), 435, [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435); P. C. Peters, *Physical Review* 136 (1964), B1224, [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224); R. A. Hulse and J. H. Taylor, *The Astrophysical Journal* 195 (1975), L51, [doi:10.1086/181708](https://doi.org/10.1086/181708); T. Damour and J. H. Taylor, *The Astrophysical Journal* 366 (1991), 501, [doi:10.1086/169585](https://doi.org/10.1086/169585); J. M. Weisberg and Y. Huang, *The Astrophysical Journal* 829 (2016), 55, [doi:10.3847/0004-637X/829/1/55](https://doi.org/10.3847/0004-637X/829/1/55).
