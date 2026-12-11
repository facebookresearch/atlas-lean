# Transition

Transition weight for rate $R$, mixing coefficient $\rho$ and distance $d$: retain the state
with weight $e^{-R d}$; after a coancestry change, redraw it from the two-state law `stateMass`, so
the entry from $s$ to $t$ is $e^{-R d}\,[s = t] + (1 - e^{-R d})\,\pi_\rho(t)$ with
$\pi_\rho(\mathtt{true}) = \rho$ and $\pi_\rho(\mathtt{false}) = 1 - \rho$. For $R > 0$ and
$d \ge 0$ these weights are transition probabilities. Distances are in Morgans.
