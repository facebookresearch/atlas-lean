# Becker–Döring cluster-size coagulation-fragmentation equations

The depleting-monomer Becker–Döring equations (the Penrose–Lebowitz modification of the fixed-monomer Becker–Döring system) are an infinite system of ODEs tracking cluster concentrations $c_\ell(t) \ge 0$ ($\ell \ge 1$) that evolve through single-monomer attachment and detachment.

**Definition.** The page assumes strictly positive coagulation (monomer-attachment) rate constants $(a_\ell)_{\ell \ge 1}$ ($a_\ell > 0$) and fragmentation (monomer-detachment) rate constants $(b_\ell)_{\ell \ge 2}$ ($b_\ell > 0$); Ball, Carr, and Penrose (1986) allow nonnegative constants in Section 1 and assume strict positivity as Eq. (4.2) in Section 4. For a sequence of nonnegative cluster concentrations $c(t) = (c_\ell(t))_{\ell \ge 1}$ with finite total mass $\sum_{\ell=1}^\infty \ell c_\ell(t) < \infty$, define for each $\ell \ge 1$ the net **monomer-exchange flux** from size $\ell$ to size $\ell + 1$ by

$$
J_\ell(c) = a_\ell c_1 c_\ell - b_{\ell+1} c_{\ell+1}, \qquad \ell \ge 1.
$$

The **Becker–Döring cluster-size equations** (Penrose–Lebowitz depleting-monomer form, Ball, Carr, and Penrose 1986, Section 1, Eqs. (1.1)–(1.2)) are the infinite-dimensional ODE system

$$
\frac{dc_\ell}{dt} = J_{\ell - 1}(c) - J_\ell(c) \qquad (\ell \ge 2),
$$

$$
\frac{dc_1}{dt} = -2 J_1(c) - \sum_{\ell = 2}^\infty J_\ell(c).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- J. M. Ball, J. Carr, and O. Penrose, "The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions", *Communications in Mathematical Physics* 104 (1986), 657–692, Section 1, Eqs. (1.1)–(1.2), [doi:10.1007/BF01211070](https://doi.org/10.1007/BF01211070).
- R. Becker and W. Döring, "Kinetische Behandlung der Keimbildung in übersättigten Dämpfen", *Annalen der Physik* 416 (1935), 719–752, [doi:10.1002/andp.19354160806](https://doi.org/10.1002/andp.19354160806).
