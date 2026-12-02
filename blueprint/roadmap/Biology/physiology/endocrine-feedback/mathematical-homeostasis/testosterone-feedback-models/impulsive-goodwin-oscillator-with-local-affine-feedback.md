# Impulsive Goodwin oscillator with local affine feedback

This model of pulsatile testosterone regulation extends the impulsive Goodwin oscillator with a local continuous feedback from the effector hormone to the tropic hormone, represented by an affine function. Between pulses the dynamics are affine, and the release hormone is still fired in pulses whose timing and size depend on the effector level.

**Definition.** Let $x=(R,L,T)^\top$ be the concentrations of the release, tropic and effector hormones (GnRH, LH and testosterone). With constants $b_1,b_2,b_3,g_1,g_2>0$, a control gain $k\ge0$ and a basal level $\mu\ge0$, between the firing times

$$\dot R=-b_1R,\qquad \dot L=g_1R-b_2L-kT+\mu,\qquad \dot T=g_2L-b_3T,$$

and at the firing times $R(t_n^+)=R(t_n)+\lambda_n$, with

$$\lambda_n=\Psi\bigl(T(t_n)\bigr),\qquad t_{n+1}=t_n+\Phi\bigl(T(t_n)\bigr),\qquad t_0=0 .$$

The amplitude modulation $\Psi$ is non-increasing and the frequency modulation $\Phi$ non-decreasing, and they are bounded: $\Phi:\mathbb R\to[\Phi_1,\Phi_2]$ and $\Psi:\mathbb R\to[\Psi_1,\Psi_2]$ with $0<\Phi_1<\Phi_2<\infty$ and $0<\Psi_1<\Psi_2<\infty$. Solutions are left continuous. In matrix form, with

$$A_k=\begin{pmatrix}-b_1&0&0\\ g_1&-b_2&-k\\ 0&g_2&-b_3\end{pmatrix},\qquad B=\begin{pmatrix}1\\ 0\\ 0\end{pmatrix},\qquad C=\begin{pmatrix}0&0&1\end{pmatrix},\qquad D=\begin{pmatrix}0\\ 1\\ 0\end{pmatrix},$$

the model is $\dot x=A_kx+D\mu$, $y=Cx$ between pulses and $x(t_n^+)=x(t_n)+B\lambda_n$. With $k=\mu=0$ the equations are those of the impulsive Goodwin oscillator.

## Context

The source gives the characteristic polynomial of $A_k$ as $(\lambda+b_1)[(\lambda+b_2)(\lambda+b_3)+kg_2]$ and states that $A_k$ is Hurwitz for any $k\ge0$. For $k>0$, the source notes that $A_k$ is no longer Metzler and that the positive octant is not a forward invariant set: $L$ and $T$ can become negative, which the source interprets as hormone levels insufficient for normal functioning. Under a small-gain condition on $k$ the model is [equivalent to an impulsive Goodwin oscillator by an affine change of state](affine-reduction-of-the-locally-fed-back-impulsive-goodwin-oscillator.md). The source's cycle and ultimate-bound results are not stated here.

## Depends on

None.

## Proof depends on

None.

## Expansion

This page is a definition. The source lists $b_2,b_3,g_1,g_2>0$ and $\mu,k\ge0$ explicitly; $b_1>0$ is part of its statement that the matrix of the unforced cascade, with diagonal $-b_1,-b_2,-b_3$, is Hurwitz.

## Sources

- H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao, "Impulsive model of endocrine regulation with a local continuous feedback", *Mathematical Biosciences* 310 (2019) 128–135, <https://doi.org/10.1016/j.mbs.2019.02.006>; cited in the authors' accepted manuscript (Elsevier postprint) in the Politecnico di Torino repository, <https://iris.polito.it/bitstream/11583/2727589/1/MathBiosceinces.pdf>, whose numbering is used here: Section 2.1, Eqs. (1)–(5) and the bounds (4) on $\Phi,\Psi$; Section 2.2, the statement that the matrix in (5) is Hurwitz and Metzler; Section 2.3, Eqs. (15)–(18), the characteristic polynomial of $A_k$ and the remark that the positive octant is not forward invariant.
