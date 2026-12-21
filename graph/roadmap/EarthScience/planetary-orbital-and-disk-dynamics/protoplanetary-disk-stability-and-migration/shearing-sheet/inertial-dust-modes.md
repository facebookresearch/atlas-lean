# Inertial dust modes in an elliptical vortex

Use time in inverse orbital frequencies in a Keplerian shearing sheet, so $\Omega=1$. Let $\chi>1$, $w=\sqrt{3/(\chi^2-1)}$ and prescribe the gas velocity $(wy/\chi,-w\chi x)$ of a Goodman–Narayan–Goldreich vortex. A test particle experiences linear drag at constant rate $d>0$ with no feedback on the gas:

$$
\begin{aligned}
\ddot x-2\dot y&=3x-d(\dot x-wy/\chi),\\
\ddot y+2\dot x&=-d(\dot y+w\chi x).
\end{aligned}
$$

A complex exponent $s$ admits a mode $(x,y)=(X,Y)e^{st}$ with $(X,Y)\ne(0,0)$ exactly when

$$
s^4+2ds^3+(1+d^2)s^2+d\big[2w(\chi+1/\chi)-3\big]s+d^2w^2=0.
$$

For each $d>0$, all the exponents have strictly negative real part if and only if $\chi>2$. At $\chi=2$ the exponents, with algebraic multiplicities, are $i,-i,-d,-d$.

## Depends on

- [Force balance inside an elliptical vortex](elliptical-vortex.md)

## Proof depends on

- [Eigenvalues and the characteristic polynomial](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Routh–Hurwitz criterion](../../../../Analysis/numerical-analysis/discretization-of-differential-equations/linear-multistep-methods/absolute-stability-and-a-stability/routh-hurwitz-criterion.md)

## Sources

The main result is derived here. The following credits are for definitions and conventions only.

- [W. Lyra and M.-K. Lin, *Steady state of dust distributions in disk vortices: Observational predictions and applications to transitional disks*, arXiv:1307.3770v2 (2013; ApJ acceptance recorded on the listing, read 2026-12-21), §2, p. 3, (8), (10), vortex convention; $w=\Omega_V/\Omega$][lyraLin2013vorticesv2].
- [A. N. Youdin and J. Goodman, *Streaming instabilities in protoplanetary disks*, arXiv:astro-ph/0409263v1 (2004), §2, (3), (7), p. 5, drag convention; $d=1/\tau_s$][youdinGoodman2004streamingv1].
- [P. J. Armitage, *Lecture notes on accretion disk physics*, arXiv:2201.07262v1 (2022), §II.C, (17), (22), p. 4, Keplerian tidal and Coriolis terms][armitage2022diskv1].

[lyraLin2013vorticesv2]: https://arxiv.org/abs/1307.3770v2
[youdinGoodman2004streamingv1]: https://arxiv.org/abs/astro-ph/0409263v1
[armitage2022diskv1]: https://arxiv.org/abs/2201.07262v1
