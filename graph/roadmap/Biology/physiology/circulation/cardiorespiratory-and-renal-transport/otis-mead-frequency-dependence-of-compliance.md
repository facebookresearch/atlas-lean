# Otis-Mead frequency dependence of dynamic compliance

In a lung of parallel units with resistances $R_i$ and compliances $C_i$, the dynamic compliance and effective resistance are independent of breathing frequency exactly when all time constants $R_iC_i$ are equal; otherwise dynamic compliance falls as frequency rises.

Let $n\ge1$ lung units be connected in parallel to the airway opening, unit $i$ having resistance $R_i>0$ and compliance $C_i>0$ with time constant $\tau_i=R_iC_i$, and let them be driven by a common sinusoidal pressure of angular frequency $\omega>0$. Their total admittance is $Y(\omega)=\sum_i i\omega C_i/(1+i\omega\tau_i)$; write $1/Y(\omega)=R_{\mathrm{eff}}(\omega)+1/(i\omega C_{\mathrm{dyn}}(\omega))$ with $R_{\mathrm{eff}},C_{\mathrm{dyn}}$ real.

**Theorem (Otis, McKerrow, Bartlett, Mead, McIlroy, Selverstone and Radford, 1956).** Under the hypotheses above $R_{\mathrm{eff}}$ and $C_{\mathrm{dyn}}$ are independent of $\omega$ if and only if $\tau_1=\dots=\tau_n$, in which case

$$
C_{\mathrm{dyn}}=\sum_{i=1}^nC_i,\qquad R_{\mathrm{eff}}=\Bigl(\sum_{i=1}^nR_i^{-1}\Bigr)^{-1}.
$$

If the time constants are not all equal, $C_{\mathrm{dyn}}(\omega)$ tends to $\sum_iC_i$ as $\omega\to0$ and is strictly smaller for $\omega>0$.

## Depends on

None.

## Proof depends on

- [Two- and three-element Windkessel models](../windkessel-and-arterial-pulse-waves/two-and-three-element-windkessel-models.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Parallel resistance-compliance network driven by a common sinusoidal pressure and its complex admittance
2. Effective resistance and dynamic compliance from the real and imaginary parts of the impedance
3. Frequency independence if and only if all time constants are equal, and the decrease of dynamic compliance otherwise

## Sources

- [A. B. Otis, C. B. McKerrow, R. A. Bartlett, J. Mead, M. B. McIlroy, N. J. Selverstone and E. P. Radford Jr., *Mechanical factors in distribution of pulmonary ventilation*, J. Appl. Physiol. 8 (1956), 427-443](https://doi.org/10.1152/jappl.1956.8.4.427)
