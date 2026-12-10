# Averaged synaptic phase-interaction function ($H$-function) of coupled neural oscillators

For two identical weakly coupled neural oscillators, averaging the inner product of the infinitesimal phase response curve with the synaptic coupling over one cycle defines the periodic $H$-function governing slow phase-difference dynamics.

**Definition.** Consider two identical weakly coupled neural oscillators $\dot{x}_1 = F(x_1) + \varepsilon G(x_1, x_2)$ and $\dot{x}_2 = F(x_2) + \varepsilon G(x_2, x_1)$ ($0 < \varepsilon \ll 1$) with $T$-periodic hyperbolically stable limit cycle $x_0(t)$ and infinitesimal phase response curve $Z(t)$. The *averaged synaptic phase-interaction function* ($H$-function) $H : \mathbb{T} \to \mathbb{R}$ is defined for phase difference $\phi \in \mathbb{R}/T\mathbb{Z}$ by

$$
H(\phi) = \frac{1}{T}\int_0^T Z(t) \cdot G\bigl(x_0(t),\, x_0(t + \phi)\bigr)\, dt.
$$

In the Malkin averaged phase coordinates $(\theta_1, \theta_2)$ obeying $\dot{\theta}_1 = 1 + \varepsilon H(\theta_2 - \theta_1)$ and $\dot{\theta}_2 = 1 + \varepsilon H(\theta_1 - \theta_2)$ (up to $O(\varepsilon^2)$), the phase difference $\phi = \theta_2 - \theta_1$ satisfies the autonomous scalar equation

$$
\frac{d\phi}{dt} = \varepsilon\bigl(H(-\phi) - H(\phi)\bigr) = -2\varepsilon\, H_{\mathrm{odd}}(\phi),
$$

where $H_{\mathrm{odd}}(\phi) = \frac{1}{2}(H(\phi) - H(-\phi))$ is the odd part of $H$.

## Depends on

- [Adjoint-equation characterization of the infinitesimal phase response curve](infinitesimal-prc-adjoint-characterization.md)

## Proof depends on

None.

## Sources

- G. B. Ermentrout and N. Kopell, "Multiple pulse interactions and averaging in systems of coupled neural oscillators," *Journal of Mathematical Biology* 29(3) (1991), 195–217. <https://doi.org/10.1007/BF00160535>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>
