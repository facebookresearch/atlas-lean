# Impulsive Goodwin oscillator with local affine feedback

This model of pulsatile testosterone regulation extends the impulsive Goodwin oscillator with a local continuous feedback from the effector hormone to the tropic hormone, represented by an affine function. Between pulses the dynamics are affine, and the release hormone is still fired in pulses whose timing and size depend on the effector level.

**Definition.** Let $x=(R,L,T)^\top$ be the concentrations of the release, tropic and effector hormones (GnRH, LH and testosterone). With constants $b_2,b_3,g_1,g_2>0$, a decay rate $b_1>0$ (this page's restriction; see Expansion), a control gain $k\ge0$ and a basal level $\mu\ge0$, between the firing times

$$\dot R=-b_1R,\qquad \dot L=g_1R-b_2L-kT+\mu,\qquad \dot T=g_2L-b_3T,$$

and at the firing times $R(t_n^+)=R(t_n)+\lambda_n$, with

$$\lambda_n=\Psi\bigl(T(t_n)\bigr),\qquad t_{n+1}=t_n+\Phi\bigl(T(t_n)\bigr),\qquad t_0=0 .$$

The amplitude modulation $\Psi$ is non-increasing and the frequency modulation $\Phi$ non-decreasing, and they are bounded: $\Phi:\mathbb R\to[\Phi_1,\Phi_2]$ and $\Psi:\mathbb R\to[\Psi_1,\Psi_2]$ with $0<\Phi_1<\Phi_2<\infty$ and $0<\Psi_1<\Psi_2<\infty$. Solutions are left continuous. In matrix form, with

$$A_k=\begin{pmatrix}-b_1&0&0\\ g_1&-b_2&-k\\ 0&g_2&-b_3\end{pmatrix},\qquad B=\begin{pmatrix}1\\ 0\\ 0\end{pmatrix},\qquad C=\begin{pmatrix}0&0&1\end{pmatrix},\qquad D=\begin{pmatrix}0\\ 1\\ 0\end{pmatrix},$$

the model is $\dot x=A_kx+D\mu$, $y=Cx$ between pulses and $x(t_n^+)=x(t_n)+B\lambda_n$. With $k=\mu=0$ the equations are those of the impulsive Goodwin oscillator. They match the definition on the [continuously forced impulsive Goodwin oscillator](impulsive-goodwin-oscillator-with-exogenous-input.md) page, with zero input, only when $\Phi$ and $\Psi$ also meet that page's stronger assumptions. Those are continuity and monotonicity in its stated sense; this source does not require continuity here, and its Theorem 1 requires $C^1$-smoothness.

## Context

The characteristic polynomial of $A_k$ is $(\lambda+b_1)[(\lambda+b_2)(\lambda+b_3)+kg_2]$, so $A_k$ is Hurwitz for every $k\ge0$. But $A_k$ is not Metzler for $k>0$, so the positive orthant is no longer forward invariant: $L$ and $T$ can become negative, which the source reads as a lack of hormone. Under a small-gain condition on $k$ the model is [equivalent to an impulsive Goodwin oscillator by an affine change of state](affine-reduction-of-the-locally-fed-back-impulsive-goodwin-oscillator.md). The source's cycle and ultimate-bound results are not stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source states $b_2,b_3,g_1,g_2>0$ and $\mu,k\ge0$, and uses $b_1$ as a decay rate (for example in $e^{b_1\Phi_2}$) without stating its sign; $b_1>0$ is this page's restriction, consistent with that use.

## Sources

- H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao, "Impulsive model of endocrine regulation with a local continuous feedback", *Mathematical Biosciences* 310 (2019) 128–135, <https://doi.org/10.1016/j.mbs.2019.02.006>; read as the authors' accepted manuscript of the published article, deposited in the Politecnico di Torino repository at <https://iris.polito.it/bitstream/11583/2727589/1/MathBiosceinces.pdf> (numbering below is the manuscript's; the published version was not read): Section 2.1, Eqs. (1)–(5) and the bounds (4) on $\Phi,\Psi$; Section 2.3, Eqs. (15)–(18), the characteristic polynomial of $A_k$ and the remark that the positive orthant is not forward invariant. The displays were read in the page images.
