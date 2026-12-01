# Pituitary lactotroph model with an A-type current

This minimal model of a pituitary lactotroph's electrical activity is a Morris–Lecar-type membrane equation with a calcium current, a delayed-rectifier potassium current, a constant-conductance potassium current and an inactivating A-type potassium current. It has one fast variable, the membrane potential, and two slow gating variables, and it produces the pseudo-plateau bursting seen in pituitary cells.

**Definition.** Let $V$ (mV) be the membrane potential, $n\in[0,1]$ the activation of delayed-rectifier K$^+$ channels and $e\in[0,1]$ the fraction of A-type K$^+$ channels not inactivated. With capacitance $C>0$, time constants $\tau_n,\tau_e>0$, conductances $g_{Ca},g_K,g_A,g_L>0$, reversal potentials $V_{Ca},V_K$ and shape parameters $V_x$ and $s_x>0$ ($x=m,n,a,e$), the model is

$$C\frac{dV}{dt}=-(I_{Ca}+I_K+I_A+I_L),\qquad \tau_e\frac{de}{dt}=e_\infty(V)-e,\qquad \tau_n\frac{dn}{dt}=n_\infty(V)-n,$$

with currents

$$I_{Ca}=g_{Ca}\,m_\infty(V)(V-V_{Ca}),\quad I_K=g_Kn(V-V_K),\quad I_A=g_A\,a_\infty(V)\,e\,(V-V_K),\quad I_L=g_L(V-V_K),$$

and steady-state functions

$$x_\infty(V)=\frac{1}{1+\exp\bigl((V_x-V)/s_x\bigr)}\ \ (x=m,n,a),\qquad e_\infty(V)=\frac{1}{1+\exp\bigl((V-V_e)/s_e\bigr)} .$$

The calcium and A-type activations are instantaneous. With $v=V/k_v$ ($k_v=100$ mV), slow time $t/k_t$ ($k_t=\tau_e$) and $g_{\max}=\max\{g_{Ca},g_K,g_A,g_L\}$, the voltage equation carries the factor $1/\varepsilon$ with

$$\varepsilon=\frac{\tau_v}{k_t}=\frac{C}{k_t\,g_{\max}},\qquad \tau_v=\frac{C}{g_{\max}},$$

so for $\varepsilon\ll1$ the model is a singularly perturbed system with one fast variable $V$ and two slow variables $(n,e)$, and $C$ can serve as the singular perturbation parameter.

## Context

Without $I_A$ the model is the Morris–Lecar model, which produces impulses but not bursts. The model is a reduction of a lactotroph model in which calcium is clamped, since the bursting persists without calcium variation. Its fast–slow structure is analysed through the [critical manifold and folded singularities](folded-singularities-of-the-lactotroph-model.md) of the reduced flow.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The nondimensionalization is stated in the source as Eqs. (5.1)–(5.3); with $C=2$ pF and $g_{\max}>2$ nS one has $\tau_v<1$ ms against $\tau_e=20$ ms and $\tau_n=40$ ms.

## Sources

- T. Vo, R. Bertram, J. Tabak and M. Wechselberger, "Mixed mode oscillations as a mechanism for pseudo-plateau bursting", *Journal of Computational Neuroscience* 28(3) (2010) 443–458, <https://doi.org/10.1007/s10827-010-0226-7>; author manuscript of the published article read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC3151174/> (PubMed Central author manuscript; MathML displays; numbering is the manuscript's): Section 3, Eqs. (3.1)–(3.9) and the parameter list; Section 5, Eqs. (5.1)–(5.3), the scales $k_v$, $k_t$ and $\varepsilon=\tau_v/k_t=C/(k_tg_{\max})$.
