# Lower-integral bound for the running maximum of a time integral

Let $P$ be a measure and
$H$ a real process indexed by nonnegative time whose paths are continuous for every sample. For
$T \ge 0$,

$$\int_\Omega \sup_{0 \le t \le T} \left|\int_0^t H_s(\omega)\,ds\right|^2 dP(\omega) \le
  T \int_\Omega \int_{(0,T]} |H_s(\omega)|^2\,ds\,dP(\omega).$$

Both sides are lower integrals of nonnegative functions, so no measurability in the sample variable
is required.
