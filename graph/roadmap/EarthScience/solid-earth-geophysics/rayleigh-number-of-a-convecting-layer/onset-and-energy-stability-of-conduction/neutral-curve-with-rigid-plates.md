# The neutral curve with one or two rigid plates

Use the [Rayleigh–Bénard normal-mode problem](exchange-of-stabilities.md) with a hotter lower plate. Fix a positive Prandtl number. Either both plates are rigid or one is rigid and the other stress-free. Both are impermeable and isothermal.

For each horizontal wavenumber $k>0$ in inverse depths, put $L_k=d^2/dz^2-k^2$, where $z$ measures height in depths. Let $S(k)$ consist of the positive Rayleigh numbers $R$ admitting a nonzero vertical velocity amplitude $W\in C^6([0,1];\mathbb C)$ with

$$
L_k^3 W=-Rk^2 W\quad (0<z<1),\qquad W=L_k^2 W=0\quad (z=0,1),
$$

and with $W'=0$ at each rigid plate and $W''=0$ at any stress-free plate. Derivatives are with respect to $z$.

When $S(k)$ has a least element, define the lower neutral curve there by $R_0(k)=\min S(k)$. For a horizontally unbounded layer, a pair $(R_c,k_c)$ is critical if $k_c>0$, $R_c\in S(k_c)$ and

$$
R_c\le R\qquad\text{for every }k>0\text{ and every }R\in S(k).
$$

When both minima exist, this defines the onset Rayleigh number $R_c$ and a minimizing wavenumber $k_c$ by

$$
R_c=\min_{k>0} R_0(k),\qquad k_c>0,\qquad R_0(k_c)=R_c.
$$

## Depends on

- [Reality of Rayleigh–Bénard mode exponents](exchange-of-stabilities.md)
- [Boussinesq nondimensionalization and the Rayleigh number](../boussinesq-nondimensionalization-and-the-rayleigh-number.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The following are reported numerical values, not exact equalities. For two rigid plates Cross and Hohenberg report $1707.76$ for $R_c$ and $3.117$ for $k_c$ (§VIII.A.2, p. 964, (8.11a,b)). For mixed plates Slinn lists $1101$ and $2.682$, respectively (Lecture 13, p. 3). With either plate free and the other rigid, Goluskin's spectral collocation gives the numerical approximations $1100.65$ and $2.6823$ (§2.1.2, pp. 29–31, Table 2.2, RB1). Wantland also tabulates $1100.65$ for $R_c$ with mixed boundaries (p. 5, Table I).

## Sources

- D. N. Slinn, *Hydrodynamic Stability*, University of Florida, PDFs dated 10 November 2004: [Lecture 11](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-11.pdf), pp. 2–4 (mode and wall conditions); [Lecture 12](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-12.pdf), pp. 1–3 (neutral equation); [Lecture 13](https://faculty.eng.ufl.edu/donald-slinn/wp-content/uploads/sites/326/2020/11/Stability-lecture-13.pdf), pp. 1–3 (neutral curves, minimization and rigid or mixed plates).
- A. Brandenburg, [*Handout 4: Rayleigh–Bénard problem (Part II)*](https://lcd-www.colorado.edu/~axbr9098/teach/ASTR_5410/lectures/4_Rayleigh_Benard_II/notes.pdf), University of Colorado, 31 August 2016, §1, pp. 1–2, (4), (14) and discussion after (18) (rigid plates, origin at mid-depth).
- M. C. Cross and P. C. Hohenberg, [*Pattern formation outside of equilibrium*](https://authors.library.caltech.edu/records/kpr6z-ndm09), *Reviews of Modern Physics* 65 (1993), §VIII.A, pp. 963–964, (8.4), (8.7)–(8.11) (rigid plates, $q_0$ here denoted by $k_c$).
- D. Goluskin, [*Internally heated convection and Rayleigh-Bénard convection*](https://arxiv.org/abs/1506.01656v2), arXiv:1506.01656v2, 19 November 2015, §§2.1.1–2.1.2, pp. 27–31, (2.4)–(2.5), (2.10)–(2.17), Fig. 2.2(a) and Table 2.2 (RB1, coupled velocity and temperature formulation).
- J. L. Wantland, [*A Numerical Evaluation of the Velocity and Temperature Structure in Laminar Cellular Convection between Parallel Rigid Surfaces*](https://www.osti.gov/servlets/purl/4726006), Oak Ridge National Laboratory, ORNL-4458, December 1969, pp. 4–5, Table I.
