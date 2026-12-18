# Diffusion Operator

Backward diffusion operator at time $t$ for drift $-\nabla \Psi_t$ and noise coefficient
$\sqrt{\tau}$:
$\theta \mapsto -\langle \nabla \Psi_t, \nabla \theta \rangle + (\tau / 2)\,\Delta \theta$, with
Mathlib's `gradient` and `Laplacian.laplacian`.
