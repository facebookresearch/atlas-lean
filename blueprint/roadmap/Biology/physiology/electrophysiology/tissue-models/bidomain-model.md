# Bidomain model of cardiac tissue

The bidomain model treats cardiac tissue occupying a domain $\Omega \subset \mathbb{R}^3$ over a time interval
$(0, T)$ as two superimposed continua, intracellular ($i$) and extracellular ($e$), occupying the same volume and
separated by the cell membrane. Write $Q_T = (0, T) \times \Omega$. The unknowns are the intracellular and
extracellular potentials $u_i(t, x)$ and $u_e(t, x)$, and the transmembrane potential is $v = u_i - u_e$. The data
are the conductivity tensors $M_i(t, x)$ and $M_e(t, x)$, a constant membrane surface capacitance $c_m > 0$, a
transmembrane ionic current $h(t, x, v)$, which the source describes as a nonlinear (cubic polynomial) function of
$t$, $x$ and $v$ (the conditions its analysis imposes on $h$ are listed below), and a stimulation current
$I_{\mathrm{app}}(t, x)$.

The bidomain equations are

$$c_m \partial_t v - \operatorname{div}\big(M_i(t, x)\nabla u_i\big) + h(t, x, v) = I_{\mathrm{app}}, \qquad c_m \partial_t v + \operatorname{div}\big(M_e(t, x)\nabla u_e\big) + h(t, x, v) = I_{\mathrm{app}} \qquad \text{in } Q_T,$$

completed, as in the source, by homogeneous Dirichlet conditions for both the intracellular and extracellular
potentials and by initial data for the transmembrane potential only:

$$u_j = 0 \ \text{ on } (0, T) \times \partial\Omega \quad (j = i, e), \qquad v(0, x) = v_0(x) \ \text{ for } x \in \Omega.$$

A solution is understood in the weak sense of the source's Definition 4.1, in the following form. The potentials $u_i, u_e$ are functions on $\mathbb{R} \times \mathbb{R}^3$ with $v = u_i - u_e$ at every point of $Q_T$, the boundary and initial values above holding pointwise. They lie in $L^2(Q_T)$, as do spatial weak gradients $\nabla u_i, \nabla u_e$, and for almost every $t \in (0, T)$ the slices $u_i(t, \cdot)$ and $u_e(t, \cdot)$ belong to $H^1_0(\Omega)$. The time derivative of $v$ lies in $L^2(0, T; (H^1_0(\Omega))')$: $\partial_t v = f_0 + \operatorname{div} F$ in the sense of distributions on $Q_T$ for some $f_0 \in L^2(Q_T)$ and $F \in L^2(Q_T; \mathbb{R}^3)$. For every $\psi \in C_c^\infty((-\infty, T))$ and $\varphi \in C_c^\infty(\Omega)$, every term paired below is Lebesgue integrable, and

$$\int_{Q_T} \Big(-c_m v\, \psi'(t)\varphi \pm \psi(t)\, M_j \nabla u_j \cdot \nabla\varphi + \psi(t)\, h(t, x, v)\,\varphi - \psi(t)\, I_{\mathrm{app}}\,\varphi\Big)\, dx\, dt = c_m\, \psi(0) \int_\Omega v_0\, \varphi\, dx,$$

with the sign $+$ for $j = i$ and $-$ for $j = e$. No separate initial values or time derivatives of $u_i$ and $u_e$ are required. The source tests the equations against $\varphi_j \in L^2(0, T; H^1_0(\Omega))$ and states $v(0) = v_0$ in place of the initial term.

The source's standing hypotheses on the data are as follows. $\Omega$ is a bounded open subset of $\mathbb{R}^3$ with
smooth boundary (the source says "say $C^2$") and $T > 0$. The conductivities satisfy the source's sufficient
conditions for the bidomain case: $M_j \in L^\infty(Q_T; \mathbb{R}^{3\times3})$ with $M_j(t, x)\xi \cdot \xi \ge C_M'|\xi|^2$ for
a constant $C_M' > 0$, almost every $(t, x) \in Q_T$ and every $\xi \in \mathbb{R}^3$ ($j = i, e$). With
$M_j(t, x, \xi) = M_j(t, x)\xi$, the source further assumes Carathéodory functions
$\mathcal M_j : Q_T \times \mathbb{R}^3 \to \mathbb{R}$ ($j = i, e$) such that, for almost every $(t, x) \in Q_T$ and every
$\xi \in \mathbb{R}^3$, $\partial\mathcal M_j(t, x, \xi)/\partial\xi_l = M_{j,l}(t, x, \xi)$ for $l = 1, 2, 3$ and
$|\partial_t\mathcal M_j(t, x, \xi)| \le K_1\mathcal M_j(t, x, \xi) + f_2$, for a constant $K_1$ and some $f_2 \in L^1(Q_T)$.
The ionic current $h : Q_T \times \mathbb{R} \to \mathbb{R}$ is a Carathéodory function such that, for almost every
$(t, x) \in Q_T$, $h(t, x, 0) = 0$, $(h(t, x, v_1) - h(t, x, v_2))/(v_1 - v_2) \ge -C_h$ for $v_1 \ne v_2$, and
$|\partial_t H(t, x, v)| \le K_2 H(t, x, v) + f_3$ for $H(t, x, v) = \int_0^v h(t, x, \rho)\, d\rho$, with constants
$C_h, K_2 > 0$ and some $f_3 \in L^1(Q_T)$; and
$0 < \liminf_{|v|\to\infty} h(t, x, v)/v^3 \le \limsup_{|v|\to\infty} h(t, x, v)/v^3 \le C_h'$ for every $(t, x) \in Q_T$ and a
constant $C_h' > 0$.

Only $v$ is differentiated in time, and no initial data are imposed on $u_i$ or $u_e$ separately; the source calls
the system a degenerate reaction–diffusion system. The source notes that Neumann conditions $(M_j(t, x)\nabla u_j) \cdot \eta = 0$ on $(0, T) \times \partial\Omega$, $j = i, e$, with $\eta$
the outer unit normal, could be treated as well; this page uses the Dirichlet conditions.

## Sources

- M. Bendahmane and K. H. Karlsen, "Analysis of a class of degenerate reaction-diffusion systems and the bidomain
  model of cardiac tissue", *Networks and Heterogeneous Media* 1(1) (2006), 185–218,
  <https://doi.org/10.3934/nhm.2006.1.185>; published version, Section 1 (pp. 185–186): Eqs. (1)–(3) and the remark
  on Neumann conditions that follows them; Section 3.1 (p. 190): the boundary regularity; Section 3.2 (pp. 191–192):
  the domain, conditions (22)–(23), Remark 3.2 on the conductivities, and conditions (24)–(26) on $h$ with $p = 2$; Section 4 (p. 194): Definition 4.1 (weak solution).
