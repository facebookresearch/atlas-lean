# Knowles-Cohen Analytical Scaling Laws for Nucleated Filament Assembly

In the moment equations of filamentous protein self-assembly, linearizing at early times gives fibril mass growth proportional to $\cosh(\kappa t) - 1$ with $\kappa = \sqrt{2 m_0 k_+ k_-}$ under fragmentation, which yields half-time scaling exponents $-1/2$ for fragmentation, $-(n_2+1)/2$ for secondary nucleation, and $-n_c/2$ for primary nucleation alone.

Model. Let $m_0 > 0$ be the initial monomer concentration, $P(t)$ the fibril number concentration, $M(t)$ the fibril mass concentration, and $m(t) = m_0 - M(t)$ the free monomer, with $P(0) = M(0) = 0$. Fibrils elongate at both ends with rate constant $k_+ > 0$, form by primary nucleation of order $n_c \ge 1$ with rate constant $k_n > 0$, and multiply either by fragmentation with rate constant $k_- \ge 0$ or by monomer-dependent secondary nucleation of order $n_2 \ge 0$ with rate constant $k_2 \ge 0$. Neglecting the mass of newly formed nuclei, the moment equations are

$$
\frac{dP}{dt} = k_n m^{n_c} + k_- M + k_2 m^{n_2} M, \qquad \frac{dM}{dt} = 2k_+ m P .
$$

The early-time system is obtained by replacing $m$ by $m_0$ on the right-hand sides. Put $\lambda = \sqrt{2k_+k_n m_0^{n_c}}$ and $\kappa = \sqrt{2k_+ m_0 (k_- + k_2 m_0^{n_2})}$.

Theorem. If $\kappa > 0$, the early-time system has the unique solution

$$
M(t) = m_0\, \frac{\lambda^2}{\kappa^2}\bigl(\cosh(\kappa t) - 1\bigr), \qquad P(t) = \frac{\lambda^2}{2k_+\kappa}\sinh(\kappa t),
$$

and if $\kappa = 0$ (primary nucleation only) it is $M(t) = \tfrac12 m_0 \lambda^2 t^2$. For $\theta \in (0,1)$ let $t_\theta$ be the time at which this early-time mass reaches $\theta m_0$, so that $t_\theta = \kappa^{-1}\operatorname{arccosh}(1 + \theta\kappa^2/\lambda^2)$ when $\kappa > 0$ and $t_\theta = \sqrt{2\theta}/\lambda$ when $\kappa = 0$. Then, with all rate constants fixed:

(i) primary nucleation only ($k_- = k_2 = 0$): $t_\theta \propto m_0^{-n_c/2}$ exactly;

(ii) fragmentation only ($k_2 = 0$, $k_- > 0$): the scaling exponent $\partial \log t_\theta/\partial \log m_0$ tends to $-1/2$ in the fragmentation-dominated regime $\kappa^2/\lambda^2 = k_- m_0^{1 - n_c}/k_n \to \infty$;

(iii) secondary nucleation only ($k_- = 0$, $k_2 > 0$): the scaling exponent tends to $-(n_2 + 1)/2$ in the regime $\kappa^2/\lambda^2 = k_2 m_0^{n_2 + 1 - n_c}/k_n \to \infty$.

## Context

These closed forms made it possible to identify the dominant microscopic mechanism of amyloid formation, such as fragmentation versus surface-catalysed secondary nucleation, from the concentration dependence of macroscopic aggregation half-times.

## Depends on

None.

## Proof depends on

None.

## Expansion

The early-time system is linear with constant coefficients: differentiating the mass equation gives $\ddot M = \kappa^2 M + m_0\lambda^2$ with $M(0) = 0$ and $\dot M(0) = 0$, whose unique solution is the stated hyperbolic cosine, and $P = \dot M/(2k_+ m_0)$. Solving $M(t_\theta) = \theta m_0$ gives the explicit half-time, and the scaling exponents follow by differentiating $\log t_\theta = -\log\kappa + \log\operatorname{arccosh}(1 + \theta\kappa^2/\lambda^2)$ with respect to $\log m_0$: the first term contributes $-1/2$ or $-(n_2+1)/2$, while the second contributes a factor of order $1/\log(\kappa^2/\lambda^2)$, which vanishes in the stated regimes. Missing sub-lemmas for the full nonlinear statements are the self-consistent fixed-point solutions of Knowles et al. and Cohen et al. and the proof that their half-times have the same leading exponents; prerequisites for the stated linearized theorem are uniqueness for linear ODEs and properties of $\cosh$ and $\operatorname{arccosh}$.

## Sources

- T. P. J. Knowles et al., An analytical solution to the kinetics of breakable filament assembly, Science 326 (2009), 1533-1537. [doi:10.1126/science.1178250](https://doi.org/10.1126/science.1178250)
- S. I. A. Cohen, M. Vendruscolo, C. M. Dobson and T. P. J. Knowles, From macroscopic measurements to microscopic mechanisms of protein aggregation, J. Mol. Biol. 421 (2012), 160-171. [doi:10.1016/j.jmb.2012.02.031](https://doi.org/10.1016/j.jmb.2012.02.031)
