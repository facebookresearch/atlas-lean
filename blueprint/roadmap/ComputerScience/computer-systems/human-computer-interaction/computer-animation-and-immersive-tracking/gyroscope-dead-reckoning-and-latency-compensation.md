# Gyroscope dead reckoning and latency compensation in head tracking

Head-mounted displays track 3D head orientation by integrating gyroscope angular-velocity samples, correcting accumulated drift with external reference fields, and predicting orientation forward across the motion-to-photons latency interval.

**Dead-reckoning update (definition).** Time is sampled at steps of $\Delta t > 0$ ($1\,\mathrm{ms}$, or $1000\,\mathrm{Hz}$, in the cited system). At step $k$, the gyroscope returns an angular-velocity reading $\tilde{\omega}[k] \in \mathbb{R}^3$ in $\mathrm{rad}/\mathrm{s}$ in the local sensor frame. Set $\ell = \|\tilde{\omega}[k]\|$ and, for $\ell > 0$, $v = \tilde{\omega}[k]/\ell$. Writing $q(v, \theta) = \big(\cos(\theta/2),\ v\sin(\theta/2)\big)$ for the unit quaternion of a rotation by $\theta$ about $v$, the estimated orientation $\hat{q}[k]$ is updated from an initial orientation $\hat{q}[0]$ by

$$
\hat{q}[k+1] = \hat{q}[k] \ast q(v, \ell\,\Delta t)
$$

for $\ell > 0$, and $\hat{q}[k+1] = \hat{q}[k]$ when $\ell = 0$, where $\ast$ denotes quaternion multiplication on the right because $\tilde{\omega}[k]$ is expressed in the local sensor frame (converting to the global frame multiplies on the left).

**Drift error (definition).** Letting $q(t)$ denote the true orientation, LaValle (2023, Eq. (9.19)) defines the 3D rotational drift error as

$$
d(t) = q(t) \ast \hat{q}^{-1}(t),
$$

which equals the identity quaternion when $\hat{q}(t) = q(t)$ and satisfies $q(t) = d(t) \ast \hat{q}(t)$; LaValle et al. (2014, Eq. (5)) also write the componentwise difference $e[k] = \hat{q}[k] - q[k]$. Drift is decomposed into tilt error (pitch and roll, corrected via accelerometer gravity readings) and yaw error (corrected via magnetometer or external heading readings).

**Latency interval and prediction (definitions).** The *motion-to-photons latency* (or *latency interval*) $L \ge 0$ is the time from a head movement to the corresponding updated light reaching the eye, spanning sensing, transfer, fusion, simulation, rendering, and display update. Over interval $L$:

1. *no prediction* renders $\hat{q}(t)$;
2. *constant-rate prediction* assumes constant angular velocity over $L$ and renders $\hat{q}(t) \ast q(v, \ell L)$ (using $\hat{q}(t)$ when $\ell = 0$);
3. *constant-acceleration prediction* additionally extrapolates the estimated angular acceleration over $L$.

**Engineering reports (attributed, not settled thresholds).** LaValle et al. (2014) report $30$–$50\,\mathrm{ms}$ latencies in their headsets, cite a commonly quoted $60\,\mathrm{ms}$ acceptability bound and $20\,\mathrm{ms}$ imperceptibility target from prior literature, and report good predictive performance up to $50\,\mathrm{ms}$; LaValle (2023, Section 7.4) reports $15$–$25\,\mathrm{ms}$ latencies on later systems compensated by prediction. These figures are system reports and cited guidelines, not mathematical theorems.

## Depends on

- [Unit quaternions represent rotations](../../../computational-geometry/geometric-modeling-and-rendering/unit-quaternions-represent-rotations.md)
- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md)

## Proof depends on

None.

## Expansion

The following exactness properties are derived from the definitions above.

1. Starting from the true orientation $\hat{q}[0] = q[0]$, if over a step $[k\Delta t, (k+1)\Delta t]$ the true body-frame angular velocity is constant and equal to $\tilde{\omega}[k]$, then the rotation-matrix attitude equation $\dot{R} = R[\omega]$ has solution $R((k+1)\Delta t) = R(k\Delta t)\exp([\omega]\Delta t)$, which matches right-multiplication by $q(v, \ell\Delta t)$ via the unit-quaternion homomorphism and Rodrigues' formula. Proving this formally requires a page for the constant-coefficient matrix ODE $\dot{R} = R[\omega]$.
2. Under constant body-frame angular velocity of magnitude $\ell$ over a latency interval $L$ with $\ell L \le \pi$, no prediction lags the true orientation by a rotation of angle $\ell L$, while constant-rate prediction is exact. For example, at $200^\circ/\mathrm{s}$ with $L = 40\,\mathrm{ms}$, no prediction lags by $8^\circ$.

## Sources

- S. M. LaValle, *Virtual Reality*, Cambridge University Press, 2023 (open edition at [lavalle.pl/vr](https://lavalle.pl/vr/)): Section 9.1 (pp. 248–251, $1\,\mathrm{ms}$ / $1000\,\mathrm{Hz}$ sampling, drift error, complementary filtering); Section 9.2 (pp. 252–257, 3D MEMS IMU, quaternion integration Eqs. (9.14)–(9.18), multiplicative 3D drift error Eq. (9.19), tilt and yaw correction); Section 7.4 (pp. 202–208, motion-to-photons latency, $60\,\mathrm{ms}$ historical figure, $15$–$25\,\mathrm{ms}$ modern range, and prediction).
- S. M. LaValle, A. Yershova, M. Katsev and M. Antonov, "Head tracking for the Oculus Rift", *Proceedings of the 2014 IEEE International Conference on Robotics and Automation (ICRA)*, pp. 187–194, 2014, [doi:10.1109/ICRA.2014.6906608](https://doi.org/10.1109/ICRA.2014.6906608): Section II ($1000\,\mathrm{Hz}$ sampling and three-axis readings); Section III (axis-angle quaternion Eq. (1), right-multiplied local-frame update Eq. (2) with footnote 3 on local vs. global frame multiplication, and componentwise drift error Eq. (5)); Sections IV–VI (tilt and yaw drift correction); Section VII (latency interval, $30$–$50\,\mathrm{ms}$ range, cited $60\,\mathrm{ms}$ and $20\,\mathrm{ms}$ figures, and no-prediction, constant-rate and constant-acceleration methods).
- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017: Chapter 3 (exponential coordinates and body angular velocity).
