# Symmetric and polarized steady states of two coupled lamellipodia

Model a lamellipodial cell fragment as two back-to-back planar lamellipodia with filament angles $\omega, \hat\omega$ and positions $y, \hat y$. They are coupled through a constant membrane force $f_{mem}$ and a size-dependent stress-fibre force $f_{stress}(y + \hat y)$:

$$
\mu_A (\dot y + \dot{\hat y}) = -\frac{2}{L}\big(f_{mem} + f_{stress}(y + \hat y)\big) + \mu_A v (\sin\omega + \sin\hat\omega),
$$

$$
\dot\omega\, g(\omega) = \cos\omega \left(\frac{f_{stress}(y+\hat y) - f_{mem}}{4} + h(\omega)\right),
\qquad
\dot{\hat\omega}\, g(\hat\omega) = \cos\hat\omega \left(\frac{f_{stress}(y+\hat y) - f_{mem}}{4} + h(\hat\omega)\right).
$$

Here $g > 0$ and $h$ is the cross-link/myosin twisting function of the single lamellipodium.

At a steady state of $(y+\hat y,\omega,\hat\omega)$, the force satisfies

$$f_{stress}(y+\hat y)=-f_{mem}+\frac{\mu_A L v}{2}(\sin\omega+\sin\hat\omega).$$

At such a state the two edge velocities satisfy $\dot y=-\dot{\hat y}=\tfrac v2(\sin\omega-\sin\hat\omega)$ (Section 6, Eqs. (25)–(26)).

## Remarks

The source's claims beyond the statement above. For small membrane force, small $\mu_A v L$ and a small positive derivative of the size-dependent stress-fibre force, the authors report four stable steady states near the four pairs of stable single-lamellipodium angles, two symmetric and two polarized (Section 6, Theorem 3 and Eqs. (21)–(26)).

## Depends on

- [Filament-angle bistability of a planar lamellipodium](filament-angle-bistability-of-a-planar-lamellipodium.md)

## Sources

- Hirsch S, Manhart A, Schmeiser C. Mathematical modeling of myosin induced bistability of lamellipodial fragments. *Journal of Mathematical Biology* 74 (2017) 1–22. <https://doi.org/10.1007/s00285-016-1008-2>. PMCID: PMC5206284. Section 6: Eqs. (18)–(26) and Theorem 3.
