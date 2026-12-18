# Steady-state force balance and edge speeds of two coupled lamellipodia

Model a lamellipodial cell fragment as two back-to-back planar lamellipodia with filament angles $\omega, \hat\omega$ and positions $y, \hat y$. They are coupled through a constant membrane force $f_{mem}$ and a size-dependent stress-fibre force $f_{stress}(y + \hat y)$, which act on both edges. Each edge obeys its own force law, with the same forces:

$$
\mu_A \dot y = -\frac{1}{L}\big(f_{mem} + f_{stress}(y + \hat y)\big) + \mu_A v \sin\omega,
\qquad
\mu_A \dot{\hat y} = -\frac{1}{L}\big(f_{mem} + f_{stress}(y + \hat y)\big) + \mu_A v \sin\hat\omega.
$$

Adding the two gives the equation for the size $y + \hat y$:

$$
\mu_A (\dot y + \dot{\hat y}) = -\frac{2}{L}\big(f_{mem} + f_{stress}(y + \hat y)\big) + \mu_A v (\sin\omega + \sin\hat\omega).
$$

The filament angles obey

$$
\dot\omega\, g(\omega) = \cos\omega \left(\frac{f_{stress}(y+\hat y) - f_{mem}}{4} + h(\omega)\right),
\qquad
\dot{\hat\omega}\, g(\hat\omega) = \cos\hat\omega \left(\frac{f_{stress}(y+\hat y) - f_{mem}}{4} + h(\hat\omega)\right).
$$

Here $\mu_A > 0$ is the adhesion coefficient, $L > 0$ the filament length, $v$ the polymerization speed, $g > 0$, and $h$ is the cross-link/myosin twisting function of the single lamellipodium.

At a steady state of $(y+\hat y,\omega,\hat\omega)$, the force satisfies

$$f_{stress}(y+\hat y)=-f_{mem}+\frac{\mu_A L v}{2}(\sin\omega+\sin\hat\omega).$$

At such a state, substituting this force into the two edge laws gives the edge velocities $\dot y=-\dot{\hat y}=\tfrac v2(\sin\omega-\sin\hat\omega)$ (Section 6, Eqs. (25)–(26)).

## Remarks

The source's claims beyond the statement above. Under the stiffness-ratio condition of Lemma 1, $h$ has stable zeros $\omega_{10} > \omega_{30}$. The theorem requires $f_{stress}\in C^1$ with $0<f'_{stress}\le C$ for some finite $C$, and takes the membrane force, $\mu_A vL$, and a Lipschitz bound for $f_{stress}$ all to be small. Under these assumptions the authors find four stable steady states, whose angle pairs $(\omega, \hat\omega)$ are $(\omega_{CL}, \omega_{CL})$, $(\omega_{MY}, \omega_{MY})$, $(\omega_{CL}, \omega_{MY})$ or $(\omega_{MY}, \omega_{CL})$, where $\omega_{CL} = \omega_{10} + O(f_{mem} + \mu_A v L)$ and $\omega_{MY} = \omega_{30} + O(f_{mem} + \mu_A v L)$. By the edge speeds above, for $v>0$, the unequal-angle states move; the equal-angle states are stationary (Section 6, Theorem 3 and Eqs. (21)–(26)).

## Depends on

- [Filament-angle bistability of a planar lamellipodium](filament-angle-bistability-of-a-planar-lamellipodium.md)

## Sources

- Hirsch S, Manhart A, Schmeiser C. Mathematical modeling of myosin induced bistability of lamellipodial fragments. *Journal of Mathematical Biology* 74 (2017) 1–22. <https://doi.org/10.1007/s00285-016-1008-2>. PMCID: PMC5206284. Section 4: Eq. (13); Section 5: Eq. (15); Section 6: Eqs. (18)–(26) and Theorem 3.
