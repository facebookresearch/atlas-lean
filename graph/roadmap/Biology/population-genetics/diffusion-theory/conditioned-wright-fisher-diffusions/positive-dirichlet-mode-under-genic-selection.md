# Positive first Dirichlet mode under genic selection

Fix a real selection coefficient $\sigma\ne 0$ and set $g(x)=x(1-x)$. With
no mutation and killing at both endpoints, the backward eigenvalue problem is

$$L_\sigma w=\tfrac12 g w''+\sigma g w'=-\lambda w
\quad(0<x<1),\qquad w(0)=w(1)=0.$$

Among nonzero real solutions in $C[0,1]\cap C^2(0,1)$, the least decay rate
$\lambda_1$ is positive. Its eigenfunction $w_\sigma$ can be chosen strictly
positive on $(0,1)$.

Up to a nonzero constant factor, this first mode has the form

$$w_\sigma(x)=e^{-\sigma x}\sqrt{g(x)}\,S(2x-1).$$

Here $S$ is the angular oblate spheroidal function of order and degree one,
with squared parameter $-\sigma^2/4$. In the angular equation

$$\frac{d}{dz}\left((1-z^2)S'(z)\right)
+\left(a-\frac{\sigma^2}{4}(1-z^2)-\frac{1}{1-z^2}\right)S(z)=0,
\qquad -1<z<1,$$

this denotes the mode bounded at both ends with no interior zero; $a$ is
its separation constant. The overall sign is chosen to give $w_\sigma>0$.

## Depends on

- [Backward generator of the Wright–Fisher diffusion with selection](../construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/generator.md)

## Proof depends on

- [Sojourn density of the Wright–Fisher diffusion with selection](../allele-age-and-the-maruyama-effect/selection-green.md)
- [Green's representation with selection](../allele-age-and-the-maruyama-effect/generator-integral-selection-green.md)
- [The general Green kernel specializes to Kimura's sojourn density](../allele-age-and-the-maruyama-effect/green-function-eq-selection-green.md)
- [Uniqueness of the Green integral solution](../selection-duality-and-general-one-dimensional-di/eq-integral-green-function-of-diffusion.md)
- [Arzelà–Ascoli for curves on a compact interval](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/euler-polygons-and-the-peano-theorem/arzela-ascoli-for-curves-on-a-compact-interval.md)
- [Krein–Rutman theorem for continuous functions on a compact space](../../../../Analysis/operator-theory/spectral-theory/krein-rutman.md)
- [Reflecting the frequency negates the selection coefficient in the generator](../fixation-and-absorption-in-the-wright-fisher-dif/generator-neg-one-sub.md)

## Sources

- R. Griffiths, P. A. Jenkins and D. Spanò, *Wright-Fisher diffusion bridges*, [arXiv:1703.00208v3](https://arxiv.org/abs/1703.00208v3) (2017), §2, (1), §2.2, (7), and §3.4, pp. 25–26, the first mode, the boundary conditions and the substitution around (45). Their selection parameter is $\gamma=2\sigma$; §3.4 labels the favoured allele first.
- T. E. Huillet, *A branching diffusion model of selection: from the neutral Wright-Fisher case to the one including mutations*, [arXiv:1107.2504v1](https://arxiv.org/abs/1107.2504v1) (2011), §2.3, p. 8, the ordered decay rates; §2.5, case (i) on p. 10 and the example at (14) on p. 14, for the interior positivity convention and the first Dirichlet mode; §3.2, (19), and §5, (22)–(23), for the selected diffusion and the oblate spheroidal representation. The arXiv listing states that the paper is to appear in International Mathematical Forum (listing read 2026-12-21).
