# Cold-point dominance and heating dose bound

Fix a reference temperature $T_{\rm ref}$ and $z>0$. For a temperature history $U$, write $F_U(t)=\int_0^t 10^{(U(s)-T_{\rm ref})/z}\,ds$. Let $D_{\rm ref}>0$ and $N_0>0$, put $k(\theta)=(\ln 10/D_{\rm ref})10^{(\theta-T_{\rm ref})/z}$, and write $N_U(t)=N_0\exp(-\int_0^t k(U(s))\,ds)$. If $T$ and $T_{\rm cold}$ are continuous on $[0,t_f]$ and $T_{\rm cold}(s)\le T(s)$ there, then for every $t\in[0,t_f]$, both $F_{T_{\rm cold}}(t)\le F_T(t)$ and $\log_{10}(N_0/N_{T_{\rm cold}}(t))\le\log_{10}(N_0/N_T(t))$.

For $h>0$ and $T_0\le T_m$, the Newton history $H(s)=T_m-(T_m-T_0)e^{-hs}$ is nondecreasing on $\mathbb R$. For every $t\ge0$, $F_H(t)\ge(t/2)10^{(H(t/2)-T_{\rm ref})/z}$.

## Expansion

Related model theorem:

- [Log-linear inactivation under time-varying temperature](log-linear-inactivation-under-time-varying-temperature.md)

## Sources

- *Principles of Food Processing and Preservation*, module "Thermal death time curves", sections 6.4–6.8: decimal reduction time, $z$-value and $F$-value, <https://ebooks.inflibnet.ac.in/ftp1/chapter/thermal-death-time-curves/>.
