# Gibbs energy of an ideal-gas mixture

Fix a number $N \ge 1$ of species, all ideal gases, a temperature $T > 0$, a pressure $p > 0$, a standard-state pressure $p^\circ > 0$, the gas constant $R > 0$ and real numbers $\mu_1^\circ, \dots, \mu_N^\circ$, the standard chemical potentials of the species at temperature $T$. For a composition $n = (n_1, \dots, n_N) \in \mathbb{R}^N$ with every $n_i \ge 0$, write $n_{\mathrm{tot}} = \sum_{i=1}^N n_i$ for the total amount. If $n_{\mathrm{tot}} > 0$, the Gibbs energy of the mixture is

$$G(n) = \sum_{i=1}^N n_i\Big(\mu_i^\circ + RT\ln\frac{n_i\,p}{n_{\mathrm{tot}}\,p^\circ}\Big),$$

where a term with $n_i = 0$ is read as $0$. For the empty composition $n = 0$, set $G(0) = 0$. For $n_i > 0$ the bracket is the chemical potential $\mu_i$ of species $i$ in the mixture, so that $G(n) = \sum_i n_i \mu_i$.

## Remarks

The source's claims beyond the statement above. Powers and Paolucci note that $n_q \ln n_q \to 0$ as $n_q \to 0$, so that the free energy of the mixture is finite on the boundary $n_q = 0$ (§III.A, p. 852). Gordon and McBride write the Gibbs energy per kilogram of mixture and also admit pure condensed species, whose chemical potential is the standard one (§2.3, eqs. (2.5) and (2.11), pp. 4–5); this page keeps only gaseous species.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Gordon and B. J. McBride, *Computer Program for Calculation of Complex Chemical Equilibrium Compositions and Applications. I. Analysis*, NASA Reference Publication 1311, October 1994, §2.3, eqs. (2.5) and (2.11), pp. 4–5: the Gibbs energy $\sum_j \mu_j n_j$ and the chemical potential $\mu_j^\circ + RT\ln(n_j/n) + RT\ln P$ of a gaseous species, with $P$ in the unit of the standard-state pressure. [NTRS record](https://ntrs.nasa.gov/citations/19950013764)
- J. M. Powers and S. Paolucci, "Uniqueness of chemical equilibria in ideal mixtures of ideal gases", *American Journal of Physics* 76 (2008), no. 9, pp. 848–855, §II.C, eqs. (17), (18), (25) and (30) and the mixture Gibbs energy $G = \sum_i n_i g_i$, p. 850. [Author's copy](https://academicweb.nd.edu/~powers/paper.list/ajp.pdf)
- Reading a term with $n_i = 0$ as $0$, and the value $G(0) = 0$, are this definition's convention.
