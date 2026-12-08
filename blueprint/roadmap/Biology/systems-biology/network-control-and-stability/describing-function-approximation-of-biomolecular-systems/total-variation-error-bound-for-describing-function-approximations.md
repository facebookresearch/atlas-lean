# Total-variation error bound for describing function approximations

**Describing function.** Drive a system with input $u(t)=u_0+b\sin\omega t$ and suppose its output $f(t)$ is (asymptotically) periodic with frequency $\omega_0=\omega$. Writing $f(t)=\sum_{n\in\mathbb Z}C_ne^{jn\omega_0t}$ with $C_n=\frac1T\int_{-T/2}^{T/2}f(t)e^{-jn\omega_0t}\,dt$, the describing function at $(u_0,b,\omega)$ is the complex gain of the first harmonic relative to the input, $N=2C_1/(-jb)$ (amplitude ratio and phase shift of the fundamental), and the first-harmonic approximation is $f_1(t)=\sum_{|n|\le1}C_ne^{jn\omega_0t}$.

**Total variation.** For $f:[a,b]\to\mathbb R$, $V_a^b(f)=\sup_M\sum_k|f(x_{k+1})-f(x_k)|$ over partitions $M$ of $[a,b]$.

**Theorem 1 (Fourier tail bound).** If $f$ is periodic with frequency $\omega_0$ and its total variation over one period is at most $V$, the mean-square error of the truncation to the first $m$ harmonics satisfies

$$\epsilon_m^2=\|f-f_m\|_2^2\le\frac{V^2}{\pi\,\omega_0\,m}.$$

In particular the describing-function (first-harmonic) error obeys $\epsilon_1^2\le V^2/(\pi\omega_0)$.

## Expansion

Theorem 1 is the classical estimate that Fourier coefficients of a function of bounded variation decay like $|C_n|\le V/(2\pi|n|)$, so the tail $\sum_{|n|>m}|C_n|^2$ is $O(V^2/m)$; multiplying by the period converts it into the integrated square error.

## Sources

- C. R. Giardina and P. M. Chirlian, "Bounds on the truncation error of periodic signals", IEEE Transactions on Circuit Theory 19(2) (1972), 206–207.
- Dey A, Sen S, "Describing function-based approximations of biomolecular systems", IET Systems Biology 12(3) (2018), Section 3, Definition 1 and Theorem 1, <https://doi.org/10.1049/iet-syb.2017.0026>, PMCID PMC8687285.
