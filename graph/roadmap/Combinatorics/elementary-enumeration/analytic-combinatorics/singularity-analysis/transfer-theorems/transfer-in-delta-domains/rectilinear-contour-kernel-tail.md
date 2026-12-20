# Kernel tail on a rectilinear part of the Delta contour

Fix $0<\phi<\pi/2$, a real number $c$ and $0<E<1/(4\cos\phi)$. Then, for all sufficiently large integers $n$,

$$
\int_{(\log n)^2}^{En} t^{c}\Bigl(1+\frac{t\cos\phi}{n}\Bigr)^{-n}\,dt<n^{-2}.
$$

## Depends on

None.

## Proof depends on

None.

## Proof outline

For $(\log n)^2\le t\le En$, the quantity $u=t\cos\phi/n$ is below $1/4$, so $\log(1+u)>u/2$ and

$$
\Bigl(1+\frac{t\cos\phi}{n}\Bigr)^{-n}<\exp\Bigl(-\frac{\cos\phi}{2}(\log n)^2\Bigr).
$$

The integrand is therefore already exponentially small at $t=(\log n)^2$, and the integral is below $n^{-2}$ for large $n$.

## Sources

- Philippe Flajolet and Andrew Odlyzko, “Singularity analysis of generating functions”, *SIAM Journal on Discrete Mathematics* 3(2) (1990), 216–240, [§2, proof of Corollary 1, Eqs. (2.22)–(2.23), p. 224](https://doi.org/10.1137/0403019) (version read: the scan of the published article on Flajolet’s publication page).
