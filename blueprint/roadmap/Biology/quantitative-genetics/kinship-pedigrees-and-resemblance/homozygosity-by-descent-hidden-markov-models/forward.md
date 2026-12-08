# Forward

Forward weights for observations at markers numbered from zero:
$\alpha_0(t) = \pi(t)\, e_0(t, g_0)$ and
$\alpha_{k+1}(t) = e_{k+1}(t, g_{k+1}) \sum_s \alpha_k(s)\, T_{d_k}(s, t)$, where
$\pi = (\rho, 1 - \rho)$, $T_d$ is the 1R transition matrix for distance $d$ and $e_m$ is the
emission law at marker $m$.
