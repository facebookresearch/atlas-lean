# Setup

The linear-projection setting for a series ordered as $(r_t', x_t, y_t, q_t')'$.
Both control blocks may be empty. Means are constant and covariances depend only on lag.
The remote past consists just of constants. The spectral matrix (Fourier transform of the
lag covariances, without a $1/(2π)$ factor) is invertible at every real frequency. The Wold
coefficients are absolutely summable. The VAR projection with intercept `c` converges in
lag order in $L^2$, and its lag polynomial has two-sided inverse `C` with absolutely summable
coefficients. The one-step innovation Gram matrix `innovationCov` is positive definite and the LP
innovation in $x$ has positive second moment. These projection and innovation conditions are
assumptions; there is no Gaussianity requirement.

## Sources

- [M. Plagborg-Møller and C. K. Wolf, *Local Projections and VARs Estimate the Same Impulse Responses* (§2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and footnotes 9 and 11)](<https://doi.org/10.3982/ECTA17813>) (not read; unverified).
