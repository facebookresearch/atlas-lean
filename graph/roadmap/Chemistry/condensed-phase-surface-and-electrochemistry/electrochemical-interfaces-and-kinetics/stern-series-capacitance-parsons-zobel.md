# Gouy–Chapman–Stern Series Capacitance and Parsons–Zobel Linearity

In the Gouy–Chapman–Stern model the compact and diffuse layers act as capacitors in series, so at fixed electrode charge the inverse differential capacitance is the sum of the inverse compact-layer and diffuse-layer capacitances, and the Parsons–Zobel plot is a line of unit slope.

Let $\varepsilon>0$ be the solvent permittivity, $k_B T>0$ the thermal energy, $e>0$ the elementary charge, and consider a symmetric $z{:}z$ electrolyte ($z\ge 1$) with bulk ion number density $n_0>0$ of each species. The electrode carries charge density $\sigma$, the diffuse layer carries $-\sigma$ (no specific adsorption), and the total potential drop is $E=\phi_H(\sigma)+\phi_d(\sigma)$, where the compact-layer drop $\phi_H$ is a $C^1$ function of $\sigma$ alone (independent of $n_0$) with $\phi_H'(\sigma)>0$, and the diffuse-layer drop $\phi_d$ is given by Gouy–Chapman theory:

$$
\sigma=\sqrt{8\varepsilon k_B T n_0}\,\sinh\!\left(\frac{z e\phi_d}{2k_B T}\right).
$$

Define the differential capacitances $C_H(\sigma)=1/\phi_H'(\sigma)$, $C_{GC}(\sigma,n_0)=(\partial\phi_d/\partial\sigma)^{-1}$ and $C(\sigma,n_0)=(\partial E/\partial\sigma)^{-1}$, all positive. Then:

1. For every $\sigma\in\mathbb{R}$ and $n_0>0$,

    $$
    \frac{1}{C(\sigma,n_0)}=\frac{1}{C_H(\sigma)}+\frac{1}{C_{GC}(\sigma,n_0)},\qquad C_{GC}(\sigma,n_0)=\frac{z e}{2k_B T}\sqrt{\sigma^2+8\varepsilon k_B T n_0}.
    $$

2. (Parsons–Zobel.) At fixed $\sigma$, the map $n_0\mapsto(1/C_{GC},1/C)$ takes values on the line $y=x+1/C_H(\sigma)$ of slope $1$ and intercept $1/C_H(\sigma)$.

3. $C(\sigma,n_0)<\min\{C_H(\sigma),C_{GC}(\sigma,n_0)\}$, and $C(\sigma,n_0)\to C_H(\sigma)$ as $n_0\to\infty$ at fixed $\sigma$.

## Context

The series decomposition is the standard way to separate the inner (compact) layer from the diffuse layer in electrocapillary and capacitance data, and the Parsons–Zobel plot is the classical diagnostic for absence of specific adsorption.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $E=\phi_H(\sigma)+\phi_d(\sigma,n_0)$ with both terms differentiable in $\sigma$, differentiating gives $\partial E/\partial\sigma=\phi_H'+\partial\phi_d/\partial\sigma$, which is item 1 after inversion. The explicit $C_{GC}$ follows by differentiating the Gouy–Chapman relation, $d\sigma/d\phi_d=(ze/2k_BT)\sqrt{8\varepsilon k_BTn_0}\cosh(ze\phi_d/2k_BT)$, and eliminating $\cosh$ via $\cosh^2=1+\sinh^2$. Item 2 is item 1 read as a relation between $x=1/C_{GC}$ and $y=1/C$ with $C_H$ independent of $n_0$. Item 3 uses positivity of both reciprocals and $C_{GC}\to\infty$ as $n_0\to\infty$. Needed prerequisites: the one-dimensional Poisson–Boltzmann first integral yielding the Gouy–Chapman charge–potential relation, and the inverse function theorem for $\sigma\mapsto E$.

## Sources

- [R. Parsons, F. G. R. Zobel, The interphase between mercury and aqueous sodium dihydrogen phosphate, J. Electroanal. Chem. 9 (1965) 333–348](https://doi.org/10.1016/0022-0728%2865%2985029-X)
- [D. C. Grahame, The electrical double layer and the theory of electrocapillarity, Chem. Rev. 41 (1947) 441–501](https://doi.org/10.1021/cr60130a002)
