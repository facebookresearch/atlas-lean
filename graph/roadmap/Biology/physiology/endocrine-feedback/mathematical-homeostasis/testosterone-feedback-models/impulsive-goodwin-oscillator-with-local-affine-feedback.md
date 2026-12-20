# Impulsive Goodwin oscillator with local affine feedback

This model of pulsatile testosterone regulation extends the impulsive Goodwin oscillator with a local continuous feedback from the effector hormone to the tropic hormone, represented by an affine function. Between pulses the dynamics are affine, and the release hormone is still fired in pulses whose timing and size depend on the effector level.

**Definition.** Let $x=(R,L,T)^\top$ be the concentrations of the release, tropic and effector hormones (GnRH, LH and testosterone). The constants are $b_1,b_2,b_3,g_1,g_2>0$, a control gain $k\ge0$ and a basal level $\mu\ge0$. The amplitude modulation $\Psi$ is non-increasing and the frequency modulation $\Phi$ non-decreasing, and they are bounded: $\Phi:\mathbb R\to[\Phi_1,\Phi_2]$ and $\Psi:\mathbb R\to[\Psi_1,\Psi_2]$ with $0<\Phi_1<\Phi_2<\infty$ and $0<\Psi_1<\Psi_2<\infty$. The firing times $t_n$ and the amplitudes $\lambda_n$ satisfy

$$\lambda_n=\Psi\bigl(T(t_n)\bigr),\qquad t_{n+1}=t_n+\Phi\bigl(T(t_n)\bigr),\qquad t_0=0 ,$$

and $x$ is left continuous on $[0,\infty)$. A solution satisfies, on each open interval $(t_n,t_{n+1})$ between the firing times,

$$\dot R=-b_1R,\qquad \dot L=g_1R-b_2L-kT+\mu,\qquad \dot T=g_2L-b_3T,$$

and at each firing time $t_n$ the right limit of the state is $\bigl(R(t_n)+\lambda_n,\,L(t_n),\,T(t_n)\bigr)$, that is, $R(t_n^+)=R(t_n)+\lambda_n$ and $L$ and $T$ do not jump. No continuity of $\Phi$ and $\Psi$ and no forward invariance of the positive octant is assumed.

## Related topics

- The same model in matrix form, with the output equal to the testosterone coordinate and the reduction for $k=\mu=0$, is the page [Is Solution iff matrix](is-solution-iff-matrix.md); its matrices are on the pages [A](a.md), [B](b.md), [C](c.md) and [D](d.md).
- The constants and the modulation functions are on the pages [Params](params.md) and [Modulation](modulation.md), and the pulse law on [Pulse Conditions](pulse-conditions.md).

## Sources

- H. Taghvafard, A. Medvedev, A. V. Proskurnikov and M. Cao, "Impulsive model of endocrine regulation with a local continuous feedback", *Mathematical Biosciences* 310 (2019) 128–135, <https://doi.org/10.1016/j.mbs.2019.02.006>; cited in the authors' accepted manuscript (Elsevier postprint) in the Politecnico di Torino repository, <https://iris.polito.it/bitstream/11583/2727589/1/MathBiosceinces.pdf>, whose numbering is used here: Section 2.1, Eqs. (1)–(5) and the bounds (4) on $\Phi,\Psi$.
