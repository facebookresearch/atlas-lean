# Impulsive Goodwin oscillator with exogenous input

The impulsive Goodwin oscillator models non-basal testosterone regulation. GnRH is released in instantaneous pulses whose spacing and size the hypothalamus sets from the current testosterone level, and between pulses GnRH, LH and testosterone follow a linear cascade. A continuous exogenous influx of testosterone adds a forcing term.

**Definition.** Let $x=(x_1,x_2,x_3)^\top$ be the concentrations of GnRH, LH and testosterone, and

$$A=\begin{pmatrix}-b_1&0&0\\ g_1&-b_2&0\\ 0&g_2&-b_3\end{pmatrix},\qquad B=\begin{pmatrix}1\\ 0\\ 0\end{pmatrix},\qquad C=\begin{pmatrix}0&0&1\end{pmatrix},\qquad D=C^\top,$$

with elimination constants $b_1,b_2,b_3>0$ and stimulation gains $g_1,g_2\ge0$, so that $A$ is Metzler. Let $\beta(t)\ge0$ be a continuous exogenous input. The *continuously forced impulsive Goodwin oscillator* is

$$\dot x(t)=Ax(t)+D\beta(t)\quad(t\ne t_k),\qquad x(t_k^+)=x(t_k^-)+\lambda_kB,$$

with firing times and weights

$$t_{k+1}=t_k+\Phi\bigl(Cx(t_k^-)\bigr),\qquad \lambda_k=F\bigl(Cx(t_k^-)\bigr),$$

where the frequency modulation function $\Phi$ and the amplitude modulation function $F$, taken here as functions on $\mathbb R$, are continuous, each bounded below by a positive constant and above by a finite constant, with $\Phi$ nondecreasing and $F$ nonincreasing. The states, which are concentrations, are taken in $\mathbb R_+$, as in the source; that solutions remain there is not asserted. A solution starts at an initial time $t_0$, which is the first firing time (the case $k=0$ above), from the pre-pulse state $x(t_0)=x_0$; the differential equation is required at every $t>t_0$ that is not a firing time, and at every firing time $t_k$, $t_0$ included, the trajectory equals its left limit, $x(t_k)=x(t_k^-)$. With $\beta\equiv0$ the model is the autonomous impulsive Goodwin oscillator.

## Context

The decreasing $F$ and increasing $\Phi$ encode the observation that high testosterone produces sparser, smaller GnRH pulses. The input $\beta$ stands for basal secretion following the circadian rhythm, or for a continuous drug influx; this page records it only as a mathematical forcing. The source writes every solution as $x=x_p+Dx_f$, where $\dot x_p=Ax_p$ with the jumps $\lambda_kB$ and $\dot x_f=-b_3x_f+\beta$; the firing times and weights in this decomposition are those of the full model, determined by the total output $Cx=Cx_p+x_f$. The source derives from this a pointwise map between firing times and analyzes its periodic solutions, their stability, and entrainment and chaos under constant and periodic inputs. Those analyses are largely numerical bifurcation studies and are not stated here.

## Expansion

This page is a definition. The source states that $A$ is Metzler, which is the condition $g_1,g_2\ge0$; it takes the states in $\mathbb R_+$ and does not state the domain of the modulation functions.

## Sources

- A. Medvedev, P. Mattsson, Z. T. Zhusubaliyev and V. Avrutin, "Nonlinear dynamics and entrainment in a continuously forced pulse-modulated model of testosterone regulation", *Nonlinear Dynamics* 94(2) (2018) 1165–1181, <https://doi.org/10.1007/s11071-018-4416-6>; open-access published version: Section 2.1, Eqs. (1)–(3), the positivity of the states and the properties of the modulation functions; Section 2.2, Eqs. (4)–(8) and the decomposition $x=x_p+Dx_f$.
