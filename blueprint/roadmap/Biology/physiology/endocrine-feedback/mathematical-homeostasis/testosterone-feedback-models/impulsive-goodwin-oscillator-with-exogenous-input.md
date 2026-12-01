# Impulsive Goodwin oscillator with exogenous input

The impulsive Goodwin oscillator models non-basal testosterone regulation. GnRH is released in instantaneous pulses whose spacing and size the hypothalamus sets from the current testosterone level, and between pulses GnRH, LH and testosterone follow a linear cascade. A continuous exogenous influx of testosterone adds a forcing term.

**Definition.** Let $x=(x_1,x_2,x_3)^\top$ be the concentrations of GnRH, LH and testosterone, and

$$A=\begin{pmatrix}-b_1&0&0\\ g_1&-b_2&0\\ 0&g_2&-b_3\end{pmatrix},\qquad B=\begin{pmatrix}1\\ 0\\ 0\end{pmatrix},\qquad C=\begin{pmatrix}0&0&1\end{pmatrix},\qquad D=C^\top,$$

with elimination constants $b_1,b_2,b_3>0$ and stimulation gains $g_1,g_2$ ($A$ is Metzler). Let $\beta(t)\ge0$ be a continuous exogenous input. The *continuously forced impulsive Goodwin oscillator* is

$$\dot x(t)=Ax(t)+D\beta(t)\quad(t\ne t_k),\qquad x(t_k^+)=x(t_k^-)+\lambda_kB,$$

with firing times and weights

$$t_{k+1}=t_k+\Phi\bigl(Cx(t_k^-)\bigr),\qquad \lambda_k=F\bigl(Cx(t_k^-)\bigr),$$

where the frequency modulation function $\Phi:\mathbb R\to(0,\infty)$ and the amplitude modulation function $F:\mathbb R\to(0,\infty)$ are continuous, strictly positive and bounded above and below, with $\Phi$ monotonically increasing and $F$ monotonically decreasing. A solution is determined by $x(t_0)\ge0$ (componentwise; a restriction this page makes) and $t_0$, and with $\beta\equiv0$ the model is the autonomous impulsive Goodwin oscillator.

## Context

The decreasing $F$ and increasing $\Phi$ encode the observation that high testosterone produces sparser, smaller GnRH pulses. The input $\beta$ stands for basal secretion following the circadian rhythm, or for a continuous drug influx; this page records it only as a mathematical forcing. Every solution splits as $x=x_p+Dx_f$, where $\dot x_p=Ax_p$ between the inherited jumps $\lambda_kB$ and $\dot x_f=-b_3x_f+\beta$, because $AD=-b_3D$. The firing times and weights still use the total output $Cx=Cx_p+x_f$, not $Cx_p$ alone, so $x_p$ is not an autonomous closed-loop impulsive Goodwin oscillator. The source derives from this a pointwise map between firing times and analyzes its periodic solutions, their stability, and entrainment and chaos under constant and periodic inputs. Those analyses are largely numerical bifurcation studies and are not stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source does not state the sign of the stimulation gains $g_1,g_2$ explicitly, beyond calling $A$ Metzler, which requires $g_1,g_2\ge0$. Taking $\Phi$ and $F$ defined on all of $\mathbb R$ and $x(t_0)\ge0$ are this page's choices; with them the state stays in the closed non-negative orthant, because $A$ is Metzler, $\beta\ge0$ and the jumps add $\lambda_kB\ge0$.

## Sources

- A. Medvedev, P. Mattsson, Z. T. Zhusubaliyev and V. Avrutin, "Nonlinear dynamics and entrainment in a continuously forced pulse-modulated model of testosterone regulation", *Nonlinear Dynamics* 94(2) (2018) 1165–1181, <https://doi.org/10.1007/s11071-018-4416-6>; published open-access article read in its PDF at <https://doi.org/10.1007/s11071-018-4416-6>: Section 2.1, Eqs. (1)–(3) and the properties of the modulation functions; Section 2.2, Eqs. (4)–(8) and the decomposition $x=x_p+Dx_f$. The displays were checked in the page images, because the PDF's text layer drops the symbol $\Phi$.
