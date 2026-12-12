# Sobie-Susil-Tung generalized activating function for virtual electrodes

At the onset of an extracellular stimulus to resting cardiac tissue, the bidomain model gives $\chi c_m\,\partial_tv=\operatorname{div}(M_i\nabla\phi)$, the generalized activating function, whose sign changes predict virtual cathodes and anodes under unequal anisotropy.

Let cardiac tissue occupy a bounded domain $\Omega$ with smooth symmetric uniformly positive definite conductivity tensors $M_i,M_e$, membrane capacitance $c_m>0$ and membrane area per unit volume $\chi>0$, and obey the bidomain equations $\chi(c_m\partial_tv+I_{\mathrm{ion}})=\operatorname{div}(M_i\nabla u_i)$ and $\operatorname{div}(M_i\nabla u_i)+\operatorname{div}(M_e\nabla u_e)=-I_e$, with $v=u_i-u_e$, homogeneous Neumann conditions and an extracellular stimulus current density $I_e$ of zero total current. Suppose the tissue is at rest at $t=0$: $v=0$ and $I_{\mathrm{ion}}=0$ in $\Omega$.

**Theorem (Sobie, Susil and Tung, 1997).** Under the hypotheses above, at $t=0$ the potentials coincide, $u_i=u_e=\phi$, where $\phi$ solves $\operatorname{div}((M_i+M_e)\nabla\phi)=-I_e$, and

$$
\chi c_m\,\partial_tv\big|_{t=0}=S:=\operatorname{div}(M_i\nabla\phi).
$$

If $M_e=\lambda M_i$ for a constant $\lambda>0$, then $S=-I_e/(1+\lambda)$ vanishes wherever $I_e=0$; for unequal anisotropy ratios $S$ is in general nonzero away from the electrode and takes both signs (virtual cathodes and anodes).

## Depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Proof depends on

- [Bidomain model of cardiac tissue](../tissue-models/bidomain-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Bidomain equations with an extracellular stimulus applied to tissue at rest
2. At stimulus onset the transmembrane potential vanishes, so both potentials coincide and solve a single elliptic problem with the summed conductivity
3. Rate of change of transmembrane potential given by the generalized activating function, and its sign changes under unequal anisotropy

## Sources

- [E. A. Sobie, R. C. Susil and L. Tung, *A generalized activating function for predicting virtual electrodes in cardiac tissue*, Biophys. J. 73 (1997), 1410-1423](https://doi.org/10.1016/S0006-3495(97)78173-6)
