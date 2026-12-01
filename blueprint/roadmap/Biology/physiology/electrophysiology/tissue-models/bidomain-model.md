# Bidomain model of cardiac tissue

The bidomain model treats cardiac tissue occupying a domain $\Omega \subset \mathbb{R}^3$ over a time interval
$(0, T)$ as two superimposed continua, intracellular ($i$) and extracellular ($e$), occupying the same volume and
separated by the cell membrane. Write $Q_T = (0, T) \times \Omega$. The unknowns are the intracellular and
extracellular potentials $u_i(t, x)$ and $u_e(t, x)$, and the transmembrane potential is $v = u_i - u_e$. The data
are the conductivity tensors $M_i(t, x)$ and $M_e(t, x)$, a membrane surface capacitance $c_m > 0$, a transmembrane
ionic current $h(t, x, v)$, which the source takes to be a cubic polynomial in $v$ (a nonlinear function of $t$, $x$
and $v$), and a stimulation current $I_{\mathrm{app}}(t, x)$.

The bidomain equations are

$$c_m \partial_t v - \operatorname{div}\big(M_i(t, x)\nabla u_i\big) + h(t, x, v) = I_{\mathrm{app}}, \qquad c_m \partial_t v + \operatorname{div}\big(M_e(t, x)\nabla u_e\big) + h(t, x, v) = I_{\mathrm{app}} \qquad \text{in } Q_T,$$

completed, as in the source, by homogeneous Dirichlet conditions for both the intracellular and extracellular
potentials and by initial data for the transmembrane potential only:

$$u_j = 0 \ \text{ on } (0, T) \times \partial\Omega \quad (j = i, e), \qquad v(0, x) = v_0(x) \ \text{ for } x \in \Omega.$$

Only $v$ is differentiated in time, and no initial data are imposed on $u_i$ or $u_e$ separately; the source calls
the system a degenerate reaction–diffusion system. The source notes that Neumann conditions $(M_j(t, x)\nabla u_j) \cdot \eta = 0$ on $(0, T) \times \partial\Omega$, $j = i, e$, with $\eta$
the outer unit normal, could be treated as well; this page uses the Dirichlet conditions.

## Depends on

## Proof depends on

## Sources

- M. Bendahmane and K. H. Karlsen, "Analysis of a class of degenerate reaction-diffusion systems and the bidomain
  model of cardiac tissue", *Networks and Heterogeneous Media* 1(1) (2006), 185–218,
  <https://doi.org/10.3934/nhm.2006.1.185>; published version, Section 1 (pp. 185–186):
  Eqs. (1)–(3) and the remark on Neumann conditions that follows them.
