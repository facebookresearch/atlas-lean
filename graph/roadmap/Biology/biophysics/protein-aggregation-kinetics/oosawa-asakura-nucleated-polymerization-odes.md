# Oosawa–Asakura nucleated polymerization moment ODEs

The Oosawa–Asakura model describes homogeneous nucleated linear polymerization of monomers into filaments via a closed two-variable ODE system for filament number concentration $P(t)$ and free monomer concentration $m(t)$ under monomer conservation.

**Definition.** Fix critical nucleus size $n_c \in \mathbb{N}$ with $n_c \ge 2$, primary nucleation rate constant $k_n > 0$, bidirectional elongation rate constant $k_+ > 0$, and total monomer mass concentration $m_{\mathrm{tot}} > 0$. Let $P \colon [0, \infty) \to [0, \infty)$ denote the filament number concentration and $M \colon [0, \infty) \to [0, m_{\mathrm{tot}}]$ denote the polymerized monomer mass concentration, with free monomer concentration

$$
m(t) = m_{\mathrm{tot}} - M(t) \in [0, m_{\mathrm{tot}}].
$$

In the irreversible elongation-dominated limit without depolymerization, fragmentation, or secondary nucleation (setting $k_- = k_2 = k_{\mathrm{off}} = 0$ and neglecting the direct nucleus-mass term $n_c k_n m^{n_c}$ relative to $2 k_+ m P$), the **Oosawa–Asakura nucleated polymerization ODEs** are (Cohen et al. 2011, Appendix, Eqs. (85)–(86))

$$
\frac{dP}{dt} = k_n\, m(t)^{n_c},
$$

$$
\frac{dm}{dt} = -2 k_+\, m(t)\, P(t) \qquad \left(\text{equivalently } \frac{dM}{dt} = 2 k_+\, m(t)\, P(t)\right).
$$

The page assumes initial data $P(0) = P_0 \ge 0$ and $M(0) = M_0 \in [0, m_{\mathrm{tot}})$ (so $m(0) = m_{\mathrm{tot}} - M_0 > 0$).

## Depends on

- [Moment equations for nucleated polymerization with secondary pathways](../../biochemistry/molecular-biophysics/aggregation-kinetics/moment-equations-for-nucleated-polymerization-with-secondary-pathways.md)

## Proof depends on

None.

## Sources

- S. I. A. Cohen, M. Vendruscolo, M. E. Welland, C. M. Dobson, E. M. Terentjev, and T. P. J. Knowles, "Nucleated polymerization with secondary pathways. I. Time evolution of the principal moments", *The Journal of Chemical Physics* 135 (2011), 065105, Section II.A and Appendix Eqs. (84)–(86), [doi:10.1063/1.3608916](https://doi.org/10.1063/1.3608916).
- F. Oosawa and M. Kasai, "A theory of linear and helical aggregations of macromolecules", *Journal of Molecular Biology* 4 (1962), 10–21, Section 4, [doi:10.1016/S0022-2836(62)80112-0](https://doi.org/10.1016/S0022-2836(62)80112-0).
- F. Oosawa and S. Asakura, *Thermodynamics of the Polymerization of Protein* (Academic Press, 1975), Chapter 4, [ISBN 978-0-12-527050-2](https://www.sciencedirect.com/book/9780125270502/thermodynamics-of-the-polymerization-of-protein).
