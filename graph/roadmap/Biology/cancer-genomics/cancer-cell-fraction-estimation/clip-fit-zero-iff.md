# Clip Fit zero iff

Fix $0\lt \rho\le1$ and $N$ variants with depths $n_i>0$ and counts $0\le r_i\le n_i$.
Write $\theta_i(t)$ for `expectedVAF` at logit $t$ for variant $i$. Suppose logits $u_i$ attain
$0\lt \theta_i(u_i)=r_i/n_i<1$ for every $i$. For any candidate $\omega$ with
$0\lt \theta_i(\omega_i)<1$ for every $i$, $\omega$ is a CliP fit with $p\equiv0$ if and only if
$\theta_i(\omega_i)=r_i/n_i$ for every $i$.
