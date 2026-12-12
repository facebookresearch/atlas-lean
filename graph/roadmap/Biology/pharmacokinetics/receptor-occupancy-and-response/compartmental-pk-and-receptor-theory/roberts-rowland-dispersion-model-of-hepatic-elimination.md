# Roberts-Rowland dispersion model of hepatic elimination

Modelling the liver as a tube with axial dispersion number $D_N$ and efficiency number $R_N$, the steady convection-dispersion equation with closed boundaries gives an explicit hepatic availability interpolating between the well-stirred and parallel-tube models.

Let $c(z)$, $z\in[0,1]$, solve the steady normalized convection-dispersion equation $D_Nc''-c'-R_Nc=0$ with dispersion number $D_N>0$ and efficiency number $R_N\ge0$, subject to the closed boundary conditions $c(0)-D_Nc'(0)=c_{\mathrm{in}}>0$ and $c'(1)=0$. Let $F=c(1)/c_{\mathrm{in}}$ be the availability and $a=\sqrt{1+4R_ND_N}$.

**Theorem (Roberts and Rowland, 1986).** Under the hypotheses above the boundary-value problem has a unique solution, and

$$
F=\frac{4a}{(1+a)^2\exp\bigl(\frac{a-1}{2D_N}\bigr)-(1-a)^2\exp\bigl(-\frac{a+1}{2D_N}\bigr)} ,
$$

with $F\to1/(1+R_N)$ as $D_N\to\infty$ (well-stirred model) and $F\to e^{-R_N}$ as $D_N\to0$ (parallel-tube model).

## Depends on

- [Well-stirred versus parallel-tube hepatic clearance ordering](../../tracer-kinetics-and-the-central-volume-principle/pbpk-and-compartmental-identifiability/well-stirred-versus-parallel-tube-hepatic-clearance.md)

## Proof depends on

- [Well-stirred versus parallel-tube hepatic clearance ordering](../../tracer-kinetics-and-the-central-volume-principle/pbpk-and-compartmental-identifiability/well-stirred-versus-parallel-tube-hepatic-clearance.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady axial convection-dispersion equation with first-order elimination in a tubular model of the liver and closed (Danckwerts) boundary conditions
2. Explicit solution in terms of the two roots of the characteristic equation and the outlet-to-inlet ratio
3. Limits of large and small dispersion number recovering the well-stirred and parallel-tube availabilities

## Sources

- [M. S. Roberts and M. Rowland, *A dispersion model of hepatic elimination: 1. Formulation of the model and bolus considerations*, J. Pharmacokinet. Biopharm. 14 (1986), 227-260](https://doi.org/10.1007/BF01106706)
