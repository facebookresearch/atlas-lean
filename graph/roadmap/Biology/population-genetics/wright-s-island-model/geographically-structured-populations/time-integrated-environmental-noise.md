# Time-integrated environmental noise

Fix an integer $d\ge1$ and an environmental covariance kernel $g$ on $\mathbb R^d$. A time-integrated environmental noise with kernel $g$ is a centered jointly Gaussian family of real random variables $\widetilde W_t(f)$ on a probability space $(\Omega_W,\mathcal F_W,\mathbb P_W)$, indexed by $t\ge0$ and real smooth compactly supported functions $f$ on $\mathbb R^d$, with covariance

$$
\mathbb E_W[\widetilde W_t(f)\widetilde W_u(h)]=\min(t,u)\int_{\mathbb R^d}\int_{\mathbb R^d}g(x,y)f(x)h(y)\,dx\,dy
$$

for all $t,u\ge0$ and all such $f,h$. Here $\mathbb E_W$ is expectation under $\mathbb P_W$, and $dx$ and $dy$ denote Lebesgue measure.

## Depends on

- [Environmental covariance kernel](environmental-covariance-kernel.md)

## Proof depends on

None.

## Sources

- N. Biswas, A. M. Etheridge and A. Klimek, The spatial Lambda-Fleming-Viot process with fluctuating selection, Electron. J. Probab. 26 (2021), article 25, doi:10.1214/21-EJP593, Section 4.2, equation (4.7) and the preceding description of time-white noise, p. 16.
