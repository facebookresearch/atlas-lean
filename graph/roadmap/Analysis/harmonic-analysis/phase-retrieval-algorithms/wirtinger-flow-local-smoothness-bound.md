# Local smoothness from deterministic sensing bounds

Let $n,m\ge 1$ be integers, let $x\in\mathbb C^n$ have Euclidean norm one, and let $a_1,\ldots,a_m\in\mathbb C^n$ be sensing vectors. Take $y_r=|a_r^*x|^2$ for $1\le r\le m$. Write $f$ for the quadratic-loss Wirtinger flow objective, $\nabla f$ for its Wirtinger gradient, and $Y=m^{-1}\sum_{r=1}^m y_ra_ra_r^*$ for the spectral initialization matrix; $^*$ denotes conjugate transpose. Set $\delta=1/100$. Suppose $\max_{1\le r\le m}\|a_r\|_2^2\le 6n$ and that every Euclidean unit vector $u\in\mathbb C^n$ satisfies

$$
\frac1m\sum_{r=1}^m |a_r^*u|^2\le 1+\delta,
\qquad u^*Yu\le 2+\delta.
$$

For any $z\in\mathbb C^n$, choose a scalar $\omega$ of modulus one that minimizes $\|z-\omega x\|_2$, and put $e=z-\omega x$. Whenever $\|e\|_2\le 1/8$, one has

$$
\|\nabla f(z)\|_2^2
\le (3n+550)\left(\frac{1-\delta}{4}\|e\|_2^2+\frac1{10m}\sum_{r=1}^m |a_r^*e|^4\right).
$$

## Depends on

- [Wirtinger flow objective and complex gradient](wirtinger-flow-objective-and-gradient.md)

## Proof depends on

None.

## Sources

- E. J. Candès, X. Li, and M. Soltanolkotabi, “Phase retrieval via Wirtinger flow: Theory and algorithms,” IEEE Trans. Inform. Theory 61 (2015), 1985–2007, doi:10.1109/TIT.2015.2399924, arXiv:1407.1065v3, §7.7, equations (7.27)–(7.32) and the bound for radius 1/8.
