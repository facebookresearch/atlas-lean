# Sips Integral-Equation Inversion for Heterogeneous Surfaces

On a heterogeneous surface with Langmuir local isotherms, the overall isotherm is $p$ times a Stieltjes transform of the site-energy distribution, which it therefore determines uniquely; Freundlich isotherms correspond exactly to exponential distributions and Sips isotherms to a symmetric bell-shaped one.

Let $F$ be a positive Borel measure on site energies $\varepsilon\in\mathbb{R}$, $R T>0$ and $K>0$, and let the local Langmuir isotherm be $\theta_L(p,\varepsilon)=Kpe^{\varepsilon/RT}/(1+Kpe^{\varepsilon/RT})$. With $s(\varepsilon)=K^{-1}e^{-\varepsilon/RT}$ one has $\theta_L=p/(p+s)$; let $\nu$ be the image of $F$ under $s$, a positive measure on $(0,\infty)$ with $\int\frac{d\nu(s)}{1+s}<\infty$. The overall isotherm is

$$
\theta(p)=\int_{\mathbb{R}}\theta_L(p,\varepsilon)\,dF(\varepsilon)=p\int_{(0,\infty)}\frac{d\nu(s)}{p+s},\qquad p>0.
$$

**(i) Uniqueness and inversion.** $\theta$ extends holomorphically to $\mathbb{C}\setminus(-\infty,0]$, and $\theta$ on $(0,\infty)$ determines $\nu$, hence $F$, uniquely. If the boundary values $\theta(-s+i0)$ exist and are continuous on an open interval $J\subset(0,\infty)$, then on $J$ the measure $\nu$ has density

$$
\frac{d\nu}{ds}(s)=\frac{1}{\pi s}\,\mathrm{Im}\,\theta(-s+i0).
$$

**(ii) Freundlich.** For $C>0$ and $0<c<1$, $\theta(p)=Cp^{c}$ for all $p>0$ if and only if $d\nu(s)=\frac{C\sin(\pi c)}{\pi}s^{c-1}\,ds$, equivalently

$$
dF(\varepsilon)=\frac{C\sin(\pi c)}{\pi RT}K^{-c}\,e^{-c\varepsilon/RT}\,d\varepsilon,
$$

an exponential site-energy distribution (not normalizable, reflecting the unbounded Freundlich law).

**(iii) Sips (Langmuir–Freundlich).** For $p_0>0$ and $0<c<1$, $\theta(p)=(p/p_0)^c/\big(1+(p/p_0)^c\big)$ for all $p>0$ if and only if $F$ is the probability measure

$$
dF(\varepsilon)=\frac{\sin(\pi c)}{\pi RT}\,\frac{d\varepsilon}{2\cosh\big(c(\varepsilon-\varepsilon_0)/RT\big)+2\cos(\pi c)},\qquad \varepsilon_0=-RT\ln(Kp_0),
$$

which is symmetric about $\varepsilon_0$ and unimodal; as $c\to1^-$ it converges weakly to the point mass at $\varepsilon_0$, the homogeneous Langmuir case.

## Context

Adsorption on real catalyst surfaces averages over sites of different binding energies, and the inverse problem of recovering the energy distribution from a measured isotherm is central to surface characterization. Sips' analysis explains why empirical Freundlich and Langmuir–Freundlich isotherms fit heterogeneous catalysts.

## Depends on

None.

## Proof depends on

None.

## Expansion

The map $p\mapsto\int d\nu(s)/(p+s)$ is the Stieltjes transform of $\nu$, holomorphic off $(-\infty,0]$, and the Stieltjes–Perron inversion formula recovers $\nu$ from the jump across the cut; at $p=-s+i\eta$ one has $\mathrm{Im}\,(t-s+i\eta)^{-1}\to-\pi\delta(t-s)$, which gives the density formula after dividing by $p=-s$. For (ii), $\int_0^\infty s^{c-1}\frac{p}{p+s}ds=\frac{\pi}{\sin(\pi c)}p^c$ for $0<c<1$, and for (iii) the boundary value of $x/(1+x)$ with $x=(s/p_0)^ce^{i\pi c}$ has imaginary part $(s/p_0)^c\sin(\pi c)/|1+x|^2$. Converting $d\nu$ to $dF$ uses $|ds/d\varepsilon|=s/RT$, and normalization in (iii) follows from $\theta(p)\to1$ as $p\to\infty$ by monotone convergence. The prerequisites are the uniqueness and inversion theorems for Stieltjes transforms of positive measures, the beta-integral evaluation above, and change of variables for pushforward measures.

## Sources

- [R. Sips, On the structure of a catalyst surface, J. Chem. Phys. 16 (1948) 490–495](https://doi.org/10.1063/1.1746922)
- [R. Sips, On the structure of a catalyst surface. II, J. Chem. Phys. 18 (1950) 1024–1026](https://doi.org/10.1063/1.1747848)
