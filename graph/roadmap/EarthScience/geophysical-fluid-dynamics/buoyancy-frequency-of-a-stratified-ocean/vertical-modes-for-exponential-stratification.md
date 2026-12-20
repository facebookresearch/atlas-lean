# Vertical modes and frequency bound for exponential stratification

Take the [rigid-wall mode problem](rayleigh-stability-of-a-stratified-layer.md) for an inviscid incompressible layer at rest, with upwards coordinate $0\le z\le L$, depth $L>0$, downward gravity $g>0$ and equilibrium density

$$
\sigma(z)=\sigma_0 e^{\beta z},\qquad \sigma_0>0,\quad \beta\in\mathbb R\setminus\{0\}.
$$

For each horizontal wavenumber $k>0$, write the time factor as $e^{int}$, with time $t$, $i^2=-1$ and $n\in\mathbb C\setminus\{0\}$. The vertical velocity amplitudes $w$ and squared angular frequencies $n^2$ are given by

$$
w(z)=A e^{-\beta z/2}\sin\left(\frac{m\pi z}{L}\right),\qquad
n^2=\frac{-g\beta k^2}{k^2+\beta^2/4+(m\pi/L)^2},
$$

where $m=1,2,\ldots$ and $A$ is any nonzero complex constant. For $\beta<0$, each branch has $0<n^2<-g\beta$ and, with $m,L,\beta,g$ fixed, $n^2$ increases to $-g\beta$ as $k\to\infty$.

## Depends on

- [Rayleigh's stability criterion for a stratified layer at rest](rayleigh-stability-of-a-stratified-layer.md)

## Proof depends on

None.

## Sources

- Lord Rayleigh, [*Scientific Papers*, vol. II](https://archive.org/details/cu31924005544139), Cambridge University Press, 1900, art. 100 (1883), p. 203, (18)–(26), and p. 204, (27)–(29) and accompanying discussion. Here $m$ denotes Rayleigh's positive index $\alpha$, $L$ his $l$, and $k$ the horizontal wavevector's length. The dispersion relation is (27) solved for $n^2$.
