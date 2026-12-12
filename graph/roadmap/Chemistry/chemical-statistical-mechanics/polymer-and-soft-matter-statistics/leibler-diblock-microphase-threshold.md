# Leibler Microphase-Separation Threshold of Diblock Copolymers

In the random-phase approximation for an incompressible melt of A-B diblock copolymers, the inverse structure factor is $N/S(q)=F(q^2R_g^2,f)-2\chi N$, so the disordered melt becomes unstable at $(\chi N)_s=\frac12\min_xF(x,f)$; for $f=1/2$ this occurs at $qR_g\approx 1.95$ with $(\chi N)_s\approx 10.495$.

Consider a monodisperse incompressible melt of diblock copolymers with $N$ segments per chain, a fraction $f\in(0,1)$ of A segments, equal segment volumes and statistical segment lengths $b$, radius of gyration $R_g$ with $R_g^2=Nb^2/6$, and Flory parameter $\chi\in\mathbb{R}$. For $\phi\in[0,1]$ and $x>0$ define the Debye function

$$
g(\phi,x)=\frac{2\big(\phi x+e^{-\phi x}-1\big)}{x^2},
$$

and

$$
F(x,f)=\frac{g(1,x)}{g(f,x)\,g(1-f,x)-\frac14\big(g(1,x)-g(f,x)-g(1-f,x)\big)^2}.
$$

The random-phase approximation gives the disordered-phase structure factor through $N/S(q)=F(q^2R_g^2,f)-2\chi N$. Then:

1. For each $f\in(0,1)$ the denominator of $F(\cdot,f)$ is positive on $(0,\infty)$, $F(x,f)>0$, and $F(x,f)\to+\infty$ both as $x\to 0^+$ and as $x\to\infty$ (indeed $F(x,f)\sim x/(2f(1-f))$ as $x\to\infty$). Hence $F(\cdot,f)$ attains a positive minimum $F_{\min}(f)$ at some $x^*(f)\in(0,\infty)$.

2. $S(q)$ is finite and positive for every $q>0$ if and only if $2\chi N<F_{\min}(f)$; the spinodal is $(\chi N)_s=F_{\min}(f)/2$, and at the spinodal $S(q)$ diverges at the nonzero wavenumber $q^*=\sqrt{x^*(f)}/R_g$.

3. For $f=1/2$: $x^*\approx 3.785$, $q^*R_g\approx 1.946$, $F_{\min}\approx 20.990$, and $(\chi N)_s\approx 10.495$.

## Context

Leibler's theory is the foundational mean-field description of block-copolymer self-assembly. Because chain connectivity suppresses long-wavelength composition fluctuations, the instability occurs at a finite wavelength comparable to the chain size, producing microphases rather than macroscopic separation.

## Depends on

None.

## Proof depends on

None.

## Expansion

The random-phase approximation expresses $S(q)$ through the ideal single-chain correlation functions $S_{AA}=Ng(f,x)$, $S_{BB}=Ng(1-f,x)$, $S_{AB}=\frac N2\big(g(1,x)-g(f,x)-g(1-f,x)\big)$ and the incompressibility constraint, giving $N/S=F-2\chi N$. Positivity of the denominator is the Cauchy-Schwarz inequality for the positive-definite ideal correlation matrix of a connected chain; the limit $x\to 0^+$ follows from $g(\phi,x)\to\phi^2$, which makes the denominator vanish while the numerator tends to $1$, and the large-$x$ limit from $g(\phi,x)=2\phi/x-2/x^2+O(e^{-\phi x}/x^2)$. Item 2 is then immediate, and item 3 is a one-variable numerical minimization of $F(x,1/2)$. Prerequisites: the derivation of the RPA formula from linear response, the Debye function asymptotics, positivity of the correlation determinant, and a verified numerical minimization.

## Sources

- L. Leibler, Theory of microphase separation in block copolymers, Macromolecules 13 (1980) 1602-1617, [doi:10.1021/ma60078a047](https://doi.org/10.1021/ma60078a047)
