# Skinner-Kopell-Marder release and escape mechanisms in reciprocally inhibitory networks

Two relaxation-type neurons coupled by fast inhibition with a synaptic threshold oscillate in anti-phase by one of four mechanisms, intrinsic or synaptic release and escape, which determine how the network period depends on synaptic strength and threshold.

Let two cells obey $\dot v_i = f(v_i, w_i) - g\, s_j (v_i - E_{\mathrm{syn}})$, $\dot w_i = \varepsilon h(v_i, w_i)$, $i \ne j \in \{1,2\}$, with cubic $v$-nullclines, $0 < \varepsilon \ll 1$, inhibitory reversal potential $E_{\mathrm{syn}}$ below the voltage range, strength $g > 0$, and fast synapses $s_j = H(v_j - \theta_{\mathrm{syn}})$ with synaptic threshold $\theta_{\mathrm{syn}}$; in the singular limit each cell alternates between active and silent branches of its (possibly inhibited) nullcline.

**Theorem (Skinner, Kopell and Marder, 1994).** Under the hypotheses above, in the singular limit every anti-phase periodic solution switches by exactly one of four mechanisms: intrinsic release (the active cell reaches the knee of its nullcline), synaptic release (the active cell's voltage falls below $\theta_{\mathrm{syn}}$), intrinsic escape (the inhibited cell reaches the knee of its inhibited nullcline) or synaptic escape (the inhibited cell's voltage rises above $\theta_{\mathrm{syn}}$). The half-period is

$$
\frac{T}{2} = \int_{w_{\mathrm{start}}}^{w_{\mathrm{switch}}(g, \theta_{\mathrm{syn}})} \frac{dw}{\varepsilon\, h\big(v(w), w\big)} ,
$$

along the relevant branch, so that in release modes the period is insensitive to $g$ and decreases as $\theta_{\mathrm{syn}}$ rises (synaptic release), while in escape modes it increases with $g$ and decreases as $\theta_{\mathrm{syn}}$ falls (synaptic escape).

## Depends on

None.

## Proof depends on

- [Linear stability criterion for in-phase and anti-phase locking of two neural oscillators](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/macroscale-brain-networks/neural-phase-reduction/two-neuron-phase-locking-stability-criterion.md)
- [Poincaré–Bendixson theorem](../../../../Dynamics/low-dimensional-dynamics/poincar-bendixson-theorem/poincare-bendixson.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-cell relaxation model with threshold-dependent inhibition and its singular limit.
2. Classification of switching into intrinsic or synaptic release and escape.
3. Half-period formulas and their dependence on synaptic strength and threshold in each mechanism.

## Sources

- [F. K. Skinner, N. Kopell and E. Marder, *Mechanisms for oscillation and frequency control in reciprocally inhibitory model neural networks*, J. Comput. Neurosci. 1 (1994), 69-87](https://doi.org/10.1007/BF00962719)
