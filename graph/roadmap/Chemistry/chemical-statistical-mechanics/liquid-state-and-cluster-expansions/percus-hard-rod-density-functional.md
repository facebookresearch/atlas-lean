# Percus Exact Density Functional for Hard Rods

For hard rods of length $a$ in an arbitrary external potential, the exact excess free energy is $\beta F_{\mathrm{ex}}[\rho]=-\int n_0\ln(1-n_1)\,dx$ in terms of two weighted densities, and the equilibrium density solves the resulting Euler-Lagrange equation.

Let $a>0$, $\beta>0$, $\mu\in\mathbb{R}$, thermal length $\ell>0$, and let $V:\mathbb{R}\to(-\infty,+\infty]$ be measurable and bounded below with $\int_{\mathbb{R}}e^{-\beta V}\,dx<\infty$. Consider the grand canonical ensemble of hard rods on $\mathbb{R}$ whose centers $x_1,\dots,x_N$ satisfy $|x_i-x_j|\ge a$, with weight $\frac{1}{N!}\prod_i\ell^{-1}e^{\beta(\mu-V(x_i))}$, and let $\rho$ be its one-body density of centers. For a density $\rho\ge0$ define the weighted densities

$$
n_0(x)=\tfrac12\bigl(\rho(x-\tfrac a2)+\rho(x+\tfrac a2)\bigr),\qquad n_1(x)=\int_{x-a/2}^{x+a/2}\rho(y)\,dy ,
$$

and, whenever $n_1<1$ everywhere,

$$
\beta F_{\mathrm{ex}}[\rho]=-\int_{\mathbb{R}}n_0(x)\ln\bigl(1-n_1(x)\bigr)\,dx,\qquad \beta F_{\mathrm{id}}[\rho]=\int_{\mathbb{R}}\rho(x)\bigl(\ln(\ell\rho(x))-1\bigr)\,dx .
$$

**Theorem.** (i) The equilibrium density satisfies $n_1(x)<1$ for every $x\in\mathbb{R}$. (ii) For almost every $x$ with $V(x)<\infty$,

$$
\ln\bigl(\ell\rho(x)\bigr)+\beta V(x)-\beta\mu-\tfrac12\ln\bigl(1-n_1(x-\tfrac a2)\bigr)-\tfrac12\ln\bigl(1-n_1(x+\tfrac a2)\bigr)+\int_{x-a/2}^{x+a/2}\frac{n_0(y)}{1-n_1(y)}\,dy=0,
$$

which is the Euler-Lagrange equation of $F_{\mathrm{id}}+F_{\mathrm{ex}}+\int(V-\mu)\rho$. (iii) For constant $\rho\in(0,1/a)$ the functional reduces to $\beta F_{\mathrm{ex}}/L=-\rho\ln(1-\rho a)$, the exact Tonks excess free energy density.

## Context

This is one of the very few exactly known interacting density functionals, and it is the one-dimensional limit from which Rosenfeld's fundamental measure theory of hard spheres was built. It provides exact density profiles of a confined fluid in any external field.

## Depends on

None.

## Proof depends on

- [Tonks Exact Equation of State of Hard Rods](tonks-hard-rod-equation-of-state.md)

## Expansion

Order the rods on the line; the grand canonical measure is then a Markov chain in the gaps, and the one- and two-body densities of nearest neighbours satisfy an exact linear recursion, as in Tonks' computation of the uniform partition function. Percus solved this recursion to express $\beta\mu-\beta V(x)$ in terms of $\rho$, and a direct computation shows his expression coincides with the Euler-Lagrange equation in (ii). Part (i) holds because an open interval of length $a$ contains at most one center and the empty configuration has positive probability. Prerequisites include the nearest-neighbour (gap) Markov representation of one-dimensional hard-core point processes, the explicit Percus inversion formula, and functional differentiation of $F_{\mathrm{ex}}$ under the constraint $n_1<1$.

## Sources

- [J. K. Percus, Equilibrium state of a classical fluid of hard rods in an external field, J. Stat. Phys. 15 (1976) 505-511](https://doi.org/10.1007/BF01020803)
- [Y. Rosenfeld, Free-energy model for the inhomogeneous hard-sphere fluid mixture and density-functional theory of freezing, Phys. Rev. Lett. 63 (1989) 980-983](https://doi.org/10.1103/PhysRevLett.63.980)
