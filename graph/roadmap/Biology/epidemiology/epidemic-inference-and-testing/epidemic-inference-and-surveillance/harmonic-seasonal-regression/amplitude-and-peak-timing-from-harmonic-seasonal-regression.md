# Seasonal component of harmonic seasonal regression

Let $y(t)$ be a weekly incidence series (for instance, influenza-positive specimens standardized by the number tested), $t$ the week index, and $\omega = 2\pi/52.17$ the annual angular frequency in radians per week. Fit by least squares

$$y(t) \;=\; a + b\cos(\omega t) + c\sin(\omega t) + d\cos(2\omega t) + e\sin(2\omega t) + \varepsilon(t).$$

Its seasonal component is the function $t \mapsto b\cos(\omega t) + c\sin(\omega t) + d\cos(2\omega t) + e\sin(2\omega t)$.

## Remarks

The seasonal component's amplitude–phase form, the amplitudes of its annual and semi-annual harmonics, the timing of its annual peak and its periodicity ratio are stated, with their hypotheses and conventions, on [Amplitudes, annual peak and periodicity ratio of a seasonal component](../seasonal-component-spec.md).

## Expansion

The identity $b\cos\theta + c\sin\theta = \sqrt{b^2 + c^2}\cos(\theta - \operatorname{atan2}(c,b))$ follows from the cosine angle-difference formula, with $\cos\varphi = b/A$ and $\sin\varphi = c/A$, and it is maximized at $\theta = \varphi$. The regressors are fixed functions of $t$, so ordinary least squares applies; because weekly incidence is autocorrelated, confidence intervals for amplitudes, peak timing and the ratio are obtained by block bootstrap rather than from the residual variance. Applied to laboratory-confirmed influenza across 30 Chinese provinces (2005–2011), the relative annual amplitude of influenza A was about $140\%$ in the north versus $37\%$ in the south, epidemics peaked in January–February north of $33^\circ$N and in April–June south of $27^\circ$N, and provinces at intermediate latitudes had periodicity ratios above $0.6$ (semi-annual peaks). This supported vaccination campaigns timed about 4–6 months apart in northern and southern China.

## Sources

- H. Yu, W. J. Alonso, L. Feng, Y. Tan, Y. Shu, W. Yang, C. Viboud, "Characterization of regional influenza seasonality patterns in China and implications for vaccination strategies: spatio-temporal modeling of surveillance data", *PLoS Medicine* 10(11) (2013) e1001552, Abstract and Methods (seasonal regression models with annual and semi-annual harmonic terms), <https://doi.org/10.1371/journal.pmed.1001552> (PMC3864611).
