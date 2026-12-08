# Unnormalized Dirichlet kernel

For a finite set $\alpha$, real concentrations $c_a$ and a
probability vector $\theta$ on $\alpha$, the unnormalized Dirichlet kernel is
$\prod_a \theta_a^{c_a - 1}$, with real powers in Lean's convention (`Real.rpow`: $t^0 = 1$, and
$0^s = 0$ for $s \ne 0$).
