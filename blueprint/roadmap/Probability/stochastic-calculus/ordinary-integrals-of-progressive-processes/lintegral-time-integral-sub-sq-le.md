# Difference estimate for ordinary time integrals

Let $P$ be a measure and $X$, $Y$ real
processes indexed by nonnegative time whose paths are continuous for every sample. For $t \ge 0$,

$$\int_\Omega \left|\int_0^t X_s(\omega)\,ds - \int_0^t Y_s(\omega)\,ds\right|^2 dP(\omega) \le
  t \int_\Omega \int_{(0,t]} |X_s(\omega) - Y_s(\omega)|^2\,ds\,dP(\omega).$$

Both sides are lower integrals of nonnegative functions, so no measurability in the sample variable
is required.
