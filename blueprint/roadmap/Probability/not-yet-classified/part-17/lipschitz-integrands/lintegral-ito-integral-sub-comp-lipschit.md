# Lipschitz difference bound for Itô integrals

Let $B$ be a real pre-Brownian motion under
$P$ that is adapted to a filtration $F$ and whose increments $B_t - B_s$, for $s \le t$, are
independent of $F_s$. Let $X$ and $Y$ be real processes indexed by nonnegative time that are
progressively measurable for $F$ and have finite energy up to time $t$, and let $f$ be
$K$-Lipschitz. Then the Itô integrals of $f \circ X$ and $f \circ Y$ against $B$ satisfy

$$\int_\Omega \left| \int_0^t f(X_s) \, dB_s - \int_0^t f(Y_s) \, dB_s \right|^2 dP \le
  K^2 \int_\Omega \int_{(0,t]} |X_s - Y_s|^2 \, ds \, dP.$$

Nothing beyond these hypotheses is assumed of $B$ or of the filtration.
