# Two moving spectra, one unknown inclination

Two sets of lines shift back and forth in one unresolved point of light. The spectrum gives the two velocities **along the same line of sight**. Can we weigh both stars without knowing which way the orbit tilts?

## Part A. A circular orbit with exact synthetic measurements

The period is $P=5.00$ days. Positive velocities are receding. Phase $\phi$ is time modulo $P$ divided by $P$, with its zero chosen at the systemic-velocity crossing where star 1 is moving toward increasing radial velocity. The labels follow the same spectral component at every epoch. Fit a common center-of-mass velocity $\gamma$ and positive semiamplitudes $K_1,K_2$:

$$
v_1=\gamma+K_1\sin(2\pi\phi),\qquad v_2=\gamma-K_2\sin(2\pi\phi).
$$

| Phase | Star 1 (km/s) | Star 2 (km/s) |
|---|---:|---:|
| 1/12 | 45 | −30 |
| 1/4 | 70 | −80 |
| 7/12 | −5 | 70 |
| 3/4 | −30 | 120 |

**Try first.** Infer the common offset from opposite phases, fit the amplitudes, and predict the other two epochs. Which star is more massive? Give two different mass pairs compatible with every row. Then choose one more observation that could tell them apart.

**Worked solution.** At phases 1/4 and 3/4 the sines are $+1,-1$. For star 1 the midpoint of 70 and −30 is **20 km/s**, and half the range is **50 km/s**. For star 2 the midpoint of −80 and 120 is the same **20 km/s**, but half the range is **100 km/s**. The other two sines are $+1/2,-1/2$, predicting $(45,-30)$ and $(-5,70)$ km/s. The mean of the *two stars at one epoch* need not be the systemic velocity: their masses differ.

Use the [projected-mass article](../../blueprint/roadmap/Physics/astrophysics/stellar-observables/binary-projected-mass.md): barycentric balance $M_1a_1=M_2a_2$ and $K_j=2\pi a_j\sin i/P$ give $q=M_2/M_1=K_1/K_2=1/2$. The slower star is more massive. Adding the amplitudes gives a speed; multiplying by $P/(2\pi)$ gives the projected separation $a\sin i=P(K_1+K_2)/(2\pi)$, where $a=a_1+a_2$. Substituting into [Kepler's period law](../../blueprint/roadmap/Physics/classical-mechanics/gravitation-and-orbits/two-body-orbits-vis-viva-impulses-and-the-eccent/period-sq.md) gives

$$
\frac{(M_1+M_2)\sin^3 i}{M_\odot}=\frac{P(K_1+K_2)^3}{2\pi (GM_\odot)}=1.7485.
$$

Use $P=432000$ s, $K_1+K_2=150000$ m/s and nominal $GM_\odot=1.3271244\times10^{20}\,\mathrm{m^3\,s^{-2}}$ ([IAU 2015 Resolution B3, Table 1](https://arxiv.org/abs/1605.09788)). The numerator is in $\mathrm{m^3\,s^{-2}}$, so the ratio is dimensionless. At **$i=90^\circ$**, $(M_1,M_2)=(1.166,0.583)\,M_\odot$; at **$i=30^\circ$**, $(M_1,M_2)=(9.325,4.663)\,M_\odot$ (rounded). In the second orbit the masses are eight times larger, hence the separations and true speeds at the same period are twice as large, and the projection is half as large. The predicted velocities agree *exactly*, not merely to the precision of a fit.

**What breaks the degeneracy?** Eclipse contact phases and durations, fitted together with fractional radii and brightnesses, constrain $i$; a dip alone does not set $i=90^\circ$, and grazing eclipses leave correlated uncertainties. A resolved relative astrometric orbit measures the projected ellipse and its orientation; for a circular orbit its minor-to-major axis ratio is $|\cos i|$. Distance turns angular scale into a physical orbit. An unresolved photocenter is not automatically the relative orbit: its amplitude also depends on the light ratio and can vanish. Read [Pettini, *Stellar Structure and Evolution*, Lecture 4 §§4.2–4.4, especially Eqs. (4.5)–(4.9) and Fig. 4.5](https://people.ast.cam.ac.uk/~pettini/Stellar%20Structure%20Evolution/Lecture04.pdf).

## Part B. Does the same inference survive real spectra?

**Observational evidence.** Use [Morales et al. (2009), *Absolute Properties of the Low-Mass Eclipsing Binary CM Draconis*](https://arxiv.org/abs/0810.1541), **§2.2, Table 4**, not the fitted values in Table 6. [Download all 233 velocity pairs as TSV](https://vizier.cfa.harvard.edu/viz-bin/asu-tsv?-source=J%2FApJ%2F691%2F1400%2Ftable4&-out.max=unlimited) and save as `viz.tsv`. The [catalog description](https://doi.org/10.26093/cds/vizier.16911400) identifies the columns as heliocentric Julian date (TT), primary velocity and error, secondary velocity and error (km/s). The first pair is $(-74.57,-164.13)$ km/s at HJED 2445158.7745. The 4.93-year span is not continuous coverage: exposures are grouped within nights.

**Try first.** Fold the times on the photometric period, plot both velocities against phase, and mark the two conjunctions. Which points are least like center-of-mass velocities? Predict what a small eccentricity would do to a sinusoidal fit. Then compare your answer with this reproducible analysis:

```sh
# From docs/teaching, with Python 3, NumPy and the downloaded table:
python3 examples/cm_dra.py viz.tsv
```

1. **Fix what photometry supplies.** Use Table 8's $P=1.268389985$ days and mean reference $T_0=2448042.327214$ HJED. Write $x=2\pi\operatorname{frac}[(t-T_0)/P]$. Unlike Part A, phase zero is near primary eclipse, not chosen to give a rising primary velocity. Fit $v_1=\gamma+K_1 f$, $v_2=\gamma-K_2 f$ with $f=-\sin(x+\delta)$, one free phase $\delta$, both amplitudes positive. Omit phases within 0.03 cycles of either conjunction (0 and 0.5). Lines blend there, and an eclipse blocks different projected rotation velocities across a stellar disk. That leaves **216 epochs on 26 nights**. First fit unweighted; then weight each star by the inverse square of its own residual rms. The table's per-exposure errors alone need not include blending, spots or calibration errors. The fitted $\gamma$ is on the published velocity zero point, not an absolute calibration.
2. **Report uncertainty in the inferred quantities.** Keep the two velocities of an exposure together. Drop one night at a time, refit, and recompute each derived quantity $z$, including the mass sum. The jackknife standard error is $[(J-1)\sum_j(z_{(-j)}-\bar z)^2/J]^{1/2}$ for $J=26$ nights. These are uncertainties conditional on the period, model, phase cut and velocity zero point; they do not include common systematics. The reference [fit script](examples/cm_dra.py) uses only a local copy of Table 4.

| Quantity | Circular fit to Table 4 (estimate ± one standard error) |
|---|---:|
| Systemic velocity | −118.26 ± 0.10 km/s |
| Primary and secondary semiamplitudes | 72.18 ± 0.14 and 77.89 ± 0.16 km/s |
| Mass ratio, secondary/primary | 0.9267 ± 0.0032 |
| Projected total mass | 0.4442 ± 0.0014 solar masses |
| Projected primary and secondary masses | 0.2306 ± 0.0009 and 0.2137 ± 0.0008 solar masses |

![CM Draconis phased velocities and residuals: the two measured components move in opposite directions around the systemic velocity.](examples/cm-dra-velocities.svg)

*Table 4 measurements above, retained-epoch residuals below. Lines are model predictions, not interpolation between observations. Gray crosses mark the conjunction cut.*

3. **Try to disprove circularity.** Add $h\cos(2x)+k\sin(2x)$ to the common $f$. This searches for a coherent first-order eccentricity signature without forcing the full shape of an eccentric Kepler orbit. The fit gives $(h,k)=(0.0031\pm0.0019,-0.0035\pm0.0015)$; the relative harmonic amplitude is 0.0047. The primary/secondary residual rms falls only from 1.29/1.45 to 1.28/1.41 km/s. The amplitudes move by about 0.02 km/s; changing the phase cut from 0 to 0.08 cycles puts $K_1$ between 72.17 and 72.23 km/s in the tested windows. A positive harmonic amplitude alone does not establish eccentricity: even noise yields a positive norm, and spots can distort velocities.
4. **Use a different observable.** In Table 8, subtract the two fitted eclipse epochs (48042.32778 and 48042.96084 days on the same reduced date scale). The secondary arrives **98 s earlier** than half a period after the primary. For a nearly edge-on, slightly eccentric system, $e\cos\omega\simeq\pi\Delta t/(2P)=-0.0014$ (Morales et al., §4.1); the photometric period was an input, but this secondary-minus-primary offset was not. The paper's spectroscopic solution (Table 6) gives $e=0.0051\pm0.0013$, $K_1=72.23\pm0.13$ and $K_2=77.95\pm0.13$ km/s. Its eclipse-informed true masses (Table 9) are $0.2310\pm0.0009$ and $0.2141\pm0.0010$ solar masses. Compare them to the *projected* masses above; the distinction remains even though the orbit is nearly edge-on. We did not fit light curves, spots or apsidal motion.

**Verdict.** The spectroscopy and eclipse timings favor a small nonzero eccentricity. For this mass exercise the circular approximation is adequate at the quoted precision, not a property assumed of all short-period binaries. For an eccentric Kepler orbit the projected-mass formula gains a factor $(1-e^2)^{3/2}$ when expressed in terms of the true semiamplitudes. At $e=0.0051$ that factor differs from one by about $4\times10^{-5}$; the much more visible test is the phase and shape of the velocities and eclipses. Return to the [course's two open questions](physics-astrophysical-inference.md#two-open-observing-questions-december-4-2026): in each, identify an observable playing the role that eclipse timing played here.
