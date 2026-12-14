# Sea-breeze solenoidal circulation acceleration

For a closed loop in a vertical coastal plane bounded by the isobars $p_0 > p_1$ and by vertical columns over land and sea, the circulation obeys $dC/dt = R_d(\bar T_L - \bar T_S)\ln(p_0/p_1)$, so warmer land gives a circulation tendency in the sense of an onshore breeze below and offshore return flow aloft.

Assume frictionless motion $D\mathbf{u}/Dt = -\alpha\nabla p - \nabla\Phi$ of a dry ideal gas with specific volume $\alpha = R_dT/p$, in a frame whose rotation is neglected (over a loop of tens of kilometers and a few hours the change of the loop's projected equatorial area is negligible), with time-independent geopotential $\Phi$ and $C^1$ fields. Let $\Gamma(t)$ be a closed material curve and $C = \oint_{\Gamma}\mathbf{u}\cdot d\mathbf{l}$. Then **Bjerknes's circulation theorem** holds:

$$
\frac{dC}{dt} = -\oint_{\Gamma}\alpha\,dp = -\oint_{\Gamma}R_dT\,d\ln p.
$$

Consider an instant at which $\Gamma$ is the closed curve in a vertical coastal plane formed by two isobars at $p_0$ and $p_1$ ($0 < p_1 < p_0$) and two vertical segments, a land column with temperature profile $T_L(p)$ and a sea column with $T_S(p)$, traversed upward over land, seaward along $p_1$, downward over sea and landward along $p_0$. The isobars need not be horizontal; under hydrostatic balance the two columns differ in thickness by $(R_d/g)(\bar T_L - \bar T_S)\ln(p_0/p_1)$. Define the log-pressure mean temperatures

$$
\bar T_L = \frac{1}{\ln(p_0/p_1)}\int_{p_1}^{p_0}T_L\,d\ln p, \qquad \bar T_S = \frac{1}{\ln(p_0/p_1)}\int_{p_1}^{p_0}T_S\,d\ln p.
$$

Then

$$
\frac{dC}{dt} = R_d(\bar T_L - \bar T_S)\ln\frac{p_0}{p_1}.
$$

If $\bar T_L > \bar T_S$ the loop-integrated circulation increases in the sense of landward flow along $p_0$ and seaward flow along $p_1$; this fixes the tendency of the loop integral, not the pointwise surface acceleration. For example, $\bar T_L - \bar T_S = 10\ \mathrm{K}$ with $p_0/p_1 = 1000/900$ gives $dC/dt \approx 302\ \mathrm{m^2\,s^{-2}}$, a mean tangential acceleration of about $7\times10^{-3}\ \mathrm{m\,s^{-2}}$ around a loop 20 km wide and 1 km deep. For constant density the same computation reduces to [Kelvin's circulation theorem](../../../../Physics/fluid-mechanics/rotational-fluid-motion/kelvin-s-circulation-theorem.md).

## Depends on

- [Vertical absolute vorticity equation: stretching, tilting, and solenoidal generation](absolute-vorticity-equation-stretching-tilting-and-solenoidal-terms.md)

## Proof depends on

None.

## Expansion

Parametrize the material loop by $s \mapsto \mathbf{x}(s, t)$. Then $dC/dt = \oint(D\mathbf{u}/Dt)\cdot d\mathbf{l} + \oint\mathbf{u}\cdot d\mathbf{u}$, and the last integral is $\oint d(\tfrac12\lvert\mathbf{u}\rvert^2) = 0$. Substituting the momentum equation, $\oint\nabla\Phi\cdot d\mathbf{l} = 0$, leaving $-\oint\alpha\,dp$. On the given loop the isobaric legs contribute nothing to $\oint T\,d\ln p$; going up over land contributes $-R_d\int_{p_0}^{p_1}T_L\,d\ln p = R_d\bar T_L\ln(p_0/p_1)$, and going down over sea contributes $-R_d\bar T_S\ln(p_0/p_1)$.

## Sources

- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 4.1, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
