# Two-compartment model of a pre-Bötzinger neuron with somatic sodium and dendritic calcium bursting

A pre-Bötzinger inspiratory neuron is modeled by a somatic and a dendritic compartment, with membrane potentials $V_S$
and $V_D$, coupled through a conductance $g_c > 0$, with $k \in (0, 1)$ the ratio of somatic to total membrane area and
membrane capacitances $C_{mS}, C_{mD} > 0$:

$$C_{mS} \frac{dV_S}{dt} = -I_{app} - I_{Na} - I_{NaP} - I_K - \frac{g_c}{1 - k}(V_S - V_D) - g_L (V_S - V_L),$$

$$C_{mD} \frac{dV_D}{dt} = -I_{CaN} - \frac{g_c}{k}(V_D - V_S).$$

The soma carries a fast sodium current, a delayed-rectifier potassium current and a persistent sodium current, and the
dendrite carries a calcium-activated nonspecific cation current:

$$I_{Na} = g_{Na}\, m_\infty^3(V_S)\,(1 - n)\,(V_S - V_{Na}), \qquad I_K = g_K\, n^4\,(V_S - V_K),$$

$$I_{NaP} = g_{NaP}\, p_\infty(V_S)\, h\,(V_S - V_{Na}), \qquad I_{CaN} = g_{CaN}\, f([Ca]_i)\,(V_D - V_{Na}),$$

where for $x \in \{m, n, h, p\}$

$$x_\infty(V) = \frac{1}{1 + \exp\bigl((V - V_x)/s_x\bigr)},$$

and the gating variables $n$ and $h$ satisfy $dx/dt = (x_\infty(V_S) - x)/\tau_x(V_S)$ with
$\tau_x(V) = \bar\tau_x / \cosh\bigl((V - V_x)/(2 s_x)\bigr)$, with slopes $s_x \ne 0$ and $\bar\tau_x > 0$. The dendritic calcium concentration $[Ca]_i$ and the
IP3-receptor gating variable $l$ satisfy

$$\frac{d[Ca]_i}{dt} = f_i\,\bigl(J_{ER_{IN}} - J_{ER_{OUT}}\bigr), \qquad \frac{dl}{dt} = A\,\bigl(K_d - l\,([Ca]_i + K_d)\bigr),$$

with

$$J_{ER_{IN}} = \left(L_{IP_3R} + P_{IP_3R}\left[\frac{[IP_3]\,[Ca]_i\, l}{([IP_3] + K_I)([Ca]_i + K_a)}\right]^3\right)\bigl([Ca]_{ER} - [Ca]_i\bigr), \qquad J_{ER_{OUT}} = V_{SERCA}\,\frac{[Ca]_i^2}{K_{SERCA}^2 + [Ca]_i^2},$$

$$[Ca]_{ER} = \frac{[Ca]_{tot} - [Ca]_i}{\sigma}, \qquad f([Ca]) = \frac{1}{1 + (K_{CaN}/[Ca])^{n_c}}.$$

The total cellular calcium $[Ca]_{tot}$ is constant (no calcium flux across the cell membrane), the IP3 concentration
$[IP_3]$ is a constant parameter, $\sigma$ is the ratio of cytosolic to endoplasmic-reticulum volume, and all rate,
permeability, dissociation and conductance constants (including $f_i$, $A$, $\sigma$, $K_{CaN}$ and $n_c$) are positive
parameters of the model. The displayed $f([Ca])$ is defined for $[Ca] > 0$, so the model is stated on states with
$[Ca]_i > 0$; the source gives no value at $[Ca]_i = 0$. The capacitance and slope conditions and the restriction
$[Ca]_i > 0$ are page restrictions, needed for the displayed formulas to be defined, not statements of the source. The persistent sodium
conductance $g_{NaP}$ and $[IP_3]$ are the two parameters that switch the bursting mechanism.

## Depends on

## Proof depends on

## Sources

- N. Toporikova and R. J. Butera, "Two types of independent bursting mechanisms in inspiratory neurons: an integrative model", *Journal of Computational Neuroscience* 30(3) (2010), 515–528, <https://doi.org/10.1007/s10827-010-0274-z>; open-access full text of the published article (PubMed Central JATS with MathML) read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3065506/>, Section 2.1, "Mathematical model" (the two voltage equations; the currents $I_{Na}$, $I_K$, $I_{NaP}$, $I_{CaN}$; the gating equations, steady-state curves and time constants; the calcium and IP3-gating equations with the fluxes $J_{ER_{IN}}$ and $J_{ER_{OUT}}$; constant total calcium and $[Ca]_{ER}$; the activation function $f$), and Sections 3.1–3.2 (the two switching parameters $g_{NaP}$ and $[IP_3]$). The somatic compartment follows the earlier minimal persistent-sodium model of Butera and coauthors as modified by Purvis and coauthors, and the calcium equations follow Li and Rinzel; the two-compartment combination is the paper's contribution.
