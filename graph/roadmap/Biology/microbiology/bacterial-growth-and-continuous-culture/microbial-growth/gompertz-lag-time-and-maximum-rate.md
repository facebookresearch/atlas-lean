# Inflection point, maximum rate and lag time of the Gompertz growth curve

Let $y_i < y_f$, $b > 0$ and $c > 0$ be real numbers, set $A = y_f - y_i > 0$, and let

$$y(x) = y_i + A\exp\!\left(-b\,e^{-cx}\right) \qquad (x \in \mathbb{R})$$

be the [Gompertz growth curve](gompertz-growth-curve.md) with these parameters. Then:

1. **Rate.** $y$ is twice differentiable on $\mathbb{R}$, with

    $$y'(x) = A\,b\,c\,e^{-cx}\exp\!\left(-b\,e^{-cx}\right) > 0, \qquad y''(x) = A\,b\,c^2\,e^{-cx}\exp\!\left(-b\,e^{-cx}\right)\left(b\,e^{-cx} - 1\right).$$

2. **Inflection point and maximum rate.** $y''$ vanishes at exactly one point, $x_0 = (\ln b)/c$, and $y'$ attains its
   maximum over $\mathbb{R}$ at $x_0$ and at no other point, with

    $$r_{\max} = y'(x_0) = \frac{A\,c}{e}, \qquad y(x_0) = y_i + \frac{A}{e}.$$

3. **Lag time.** The tangent line to $y$ at $x_0$, $y^*(x) = r_{\max}(x - x_0) + y(x_0)$, takes the value $y_i$ at
   exactly one point,

    $$\lambda = x_0 - \frac{A}{e\,r_{\max}} = \frac{\ln b - 1}{c}.$$

    $\lambda$ is a real number of either sign: by this formula it is positive exactly when $b > e$, zero when $b = e$ and
    negative when $b < e$.

4. **Reparametrized form.** Conversely $c = e\,r_{\max}/A$ and $b = \exp\!\left(1 + e\,r_{\max}\lambda/A\right)$, so for
   every real $x$

    $$y(x) = y_i + A\exp\!\left(-\exp\!\left(1 + \frac{e\,r_{\max}}{A}\,(\lambda - x)\right)\right).$$

## Remarks

The source's claims beyond the statement above. In microbial growth kinetics $x$ is time, $\lambda$ is read as the
duration of the lag phase and $r_{\max}$ as the maximum rate, the slope of the exponential phase approximated by the
tangent at the inflection point; the curve is not symmetric about its inflection point, since $y(x_0)$ is not midway
between the asymptotes (Mockaitis, Section 3, Eq. (10), p. 8, and Section 4, pp. 11–13). Mockaitis identifies the form in item 4
with the modified Gompertz model of predictive microbiology (Section 4, p. 13). Palacios, Marín, Quinto and Wiper use
that form for the expected bacterial density at time $t \ge 0$, calling $r_{\max}$ (their $\mu$) the maximum growth rate
and $\lambda$ the time lag, and attribute it to Zwietering, Jongenburger, Rombouts and van 't Riet (1990), listed under Sources (Palacios et al.,
Section 3.1, Equation (3)). When such a curve is fitted with $y_i$ forced to $0$ to data that show
a genuine lag or several growth phases, the fitted lag can come out negative, which has no biological meaning
(Mockaitis, Section 8, p. 25).

## Depends on

- [Gompertz growth curve](gompertz-growth-curve.md)

## Proof depends on

- [Gompertz growth curve](gompertz-growth-curve.md)
- [The maximum of $x e^{-x}$ is attained only at $x = 1$](../../../../Analysis/special-functions/elementary-transcendental-functions/maximum-of-x-e-x-and-small-argument-asymptotics/mul-exp-neg-lt-exp-neg-one.md), applied to $u = b\,e^{-cx}$, since $y'(x) = A\,c\,u\,e^{-u}$

## Sources

- G. Mockaitis, "Mono- and Polyauxic Growth Kinetics: A Semi-Mechanistic Framework for Complex Biological Dynamics", *Bulletin of Mathematical Biology* 88(4) (2026), Article 55, Section 4, Eqs. (18)–(25), pp. 11–13 (first and second derivatives, inflection point $x_0 = \ln b / c$, $r_{\max} = (y_f - y_i)\,c\,e^{-1}$, lag time from the tangent at the inflection point, reparametrized form), and Section 3, Eq. (10), p. 8 (the lag time as the point where the tangent at the inflection point meets the asymptotic minimum), <https://doi.org/10.1007/s11538-026-01621-7>; preprint arXiv:2507.05960.
- A. P. Palacios, J. M. Marín, E. J. Quinto and M. P. Wiper, "Bayesian modeling of bacterial growth for multiple populations", *The Annals of Applied Statistics* 8(3) (2014), 1516–1537, Section 3.1, Equation (3) (pages 6–7 of the electronic reprint arXiv:1411.5780v1) (the form in item 4 for the expected bacterial density at time $t \ge 0$, with $N_0$, $D$, $\mu$ for $y_i$, $A$, $r_{\max}$; its attribution to Zwietering et al.), <https://doi.org/10.1214/14-AOAS720>.
- M. H. Zwietering, I. Jongenburger, F. M. Rombouts and K. van 't Riet, *Modeling of the Bacterial Growth Curve*, Applied and Environmental Microbiology 56(6) (1990), 1875–1881, <https://doi.org/10.1128/aem.56.6.1875-1881.1990> (the reparametrized form in item 4, as Palacios et al. and Mockaitis attribute it) (not read; unverified).
