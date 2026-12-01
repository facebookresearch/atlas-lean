# Integrate-and-fire model of HPA pulsatility

This model of the hypothalamic–pituitary–adrenal axis places the ultradian pulse generator in the pituitary: an integrate-and-fire membrane potential of the corticotrophs fires at a threshold and shapes ACTH release, cortisol follows ACTH after a synthesis delay and inhibits the pituitary, and the hypothalamus supplies a pulsatile CRH drive modulated by a circadian signal.

**Definition.** Let $A(t)\ge0$ and $C(t)\ge0$ be the blood concentrations of ACTH and cortisol and $V(t)\in[0,\Delta]$ a charging–discharging potential of the pituitary cells; these state domains are a restriction this page makes (see Expansion). With positive constants $k_c,k_{ca},k_a,k_v,k_{ah},k_{vh},A_0,V_0$, a delay $\tau>0$ (cortisol synthesis), a firing threshold $\Delta>0$ and a hypothalamic input $H(t)\ge0$,

$$\dot C=-k_cC+k_{ca}A(t-\tau),\qquad \dot A=-k_aA+(A_0+k_{ah}H)\,F_a(C)\,F_v(V),\qquad \dot V=-k_vV+(V_0+k_{vh}H)\,F_a(C),$$

between firing times, which are defined recursively by

$$t_0=0,\qquad t_{n+1}=\min\{t>t_n:\ V(t)=\Delta\},\qquad V(t_n^+)=0\quad(n\ge1) .$$

Here $V(0)\in[0,\Delta)$ is part of the data. $A$ and $C$ are continuous, and $V$ jumps from $\Delta$ to $0$ at each firing time $t_n$, $n\ge1$; if the threshold is never reached there are no further firings. The cortisol feedback is decreasing, in the source's choice $F_a(C)=F_0+1/(1+C/h_c)$ with $F_0,h_c>0$, and the pulse shape is $F_v(V)=e^{-k_sV}$ or $F_v(V)=Ve^{-k_sV}$ with $k_s>0$. The input is $H(t)=H_r(t)H_c(t)$, a CRH drive

$$H_r(t)=e^{-k_r(t-nT_r)}\quad(nT_r\le t<(n+1)T_r,\ n\ge0)$$

of period $T_r>0$ and decay $k_r>0$, times a non-negative circadian signal $H_c$ of period $24$ h (in the source's simulations $H_c(t)=0.55-0.45\cos(\omega(t-t_0))$, $\omega=2\pi/1440$ min$^{-1}$).

## Context

Unlike earlier HPA models with a glucocorticoid-receptor equation, ACTH can oscillate here without cortisol feedback ($F_a\equiv F_0$) and without hypothalamic input, and oscillations do not need the delay; the source reports these, and the ultradian and circadian patterns it reproduces, from analysis in its supplementary material and from simulation, which are not restated here. Cortisol feedback onto the hypothalamus is neglected.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition of the model's equations and firing rule, not of an initial-value problem. The source writes the reset as $V(t_n^+)=0$ "after the firing", without an index range; $t_0=0$ is the start of the recursion, not necessarily a firing, so this page applies the reset only at firing times $t_n$, $n\ge1$, and takes $V(0)\in[0,\Delta)$ as data. Reading the reset at $n=0$ as well would give $V(0^+)=0$; the source does not settle which is meant. The source's main text also gives no ACTH history on $[-\tau,0]$ and no initial cortisol value, so no solution of a fully specified evolution problem is asserted here. The state domains are an admissible restriction: on them every term is defined ($F_a$ needs $C>-h_c$, and $F_v$ is evaluated on $[0,\Delta]$), and they are the set on which the variables are concentrations and a charging potential reset to $0$ at threshold $\Delta$, as the source describes them.

## Sources

- A. N. Churilov and J. G. Milton, "Modeling pulsativity in the hypothalamic–pituitary–adrenal hormonal axis", *Scientific Reports* 12(1) (2022) 8480, <https://doi.org/10.1038/s41598-022-12513-w>; open-access published text read at <https://pmc.ncbi.nlm.nih.gov/articles/PMC9120490/>: Model, "Background", "Additional assumptions" and "Mathematical formulation", Eqs. (1)–(9), the choices of $F_a$ and $F_v$, the positivity of the parameters and the continuity and jump properties; displays read in the article's LaTeX/MathML.
