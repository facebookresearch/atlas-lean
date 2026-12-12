# Neumann et al. biphasic hepatitis C viral decline under interferon

If interferon blocks a fraction $\varepsilon$ of hepatitis C virion production in a chronically infected steady state, the viral load first falls to $1-\varepsilon$ of its baseline at the virion clearance rate $c$, then declines in a slower second phase governed by the infected-cell loss rate.

Let the target-cell model have uninfected cells $T$, infected cells $I$ and virions $V$, with $\dot T=s-dT-\beta TV$, $\dot I=\beta TV-\delta I$, $\dot V=(1-\varepsilon)pI-cV$ for $t\ge t_0$ and $\varepsilon=0$ before therapy, where $s,d,\beta,\delta,p,c>0$ and $\varepsilon\in(0,1]$. Suppose the system is at its chronic steady state $(T_0,I_0,V_0)$ with $V_0=pI_0/c$ at the effective start $t_0$ of therapy, and that $I(t)=I_0$ during the first phase.

**Theorem (Neumann et al., 1998).** Under the hypotheses above, during the first phase the viral load is

$$
V(t)=V_0\left(1-\varepsilon+\varepsilon\,e^{-c(t-t_0)}\right),\qquad t\ge t_0 ,
$$

so $V$ approaches $(1-\varepsilon)V_0$ at rate $c$; when $c\gg\delta$ the subsequent second phase is approximately exponential with slope $\varepsilon\delta$ (for $T$ near $T_0$), which allows $c$ and $\varepsilon$ to be estimated from early viral load and $\delta$ from the second-phase slope.

## Depends on

None.

## Proof depends on

- [Basic viral dynamics model and its within-host basic reproductive number](../../treatment-resistance-and-immune-escape/within-host-viral-dynamics/basic-viral-dynamics-model-and-its-reproductive-number.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Target-cell model with partial production block and its chronic steady state.
2. Explicit solution of the linear virion equation with frozen infected-cell density.
3. Second-phase approximation and identifiability of $c$, $\varepsilon$ and $\delta$ from biphasic data.

## Sources

- [A. U. Neumann, N. P. Lam, H. Dahari, D. R. Gretch, T. E. Wiley, T. J. Layden and A. S. Perelson, *Hepatitis C Viral Dynamics in Vivo and the Antiviral Efficacy of Interferon-α Therapy*, Science 282 (1998), 103-107](https://doi.org/10.1126/science.282.5386.103)
