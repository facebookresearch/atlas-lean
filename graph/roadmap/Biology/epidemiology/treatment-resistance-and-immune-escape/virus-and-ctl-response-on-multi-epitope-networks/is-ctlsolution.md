# Solutions of the distributed-delay CTL model

Write $u=(x,y,v,z)$ for uninfected and
infected cells, virus and CTLs. The path is continuous from $-\max(h_1,h_2)$ onwards and
nonnegative up to time zero on this interval. Only $z(0)$ matters for the CTL history, which
can be extended constantly to negative times. With the positive model parameters and normalized
kernels, for $t\ge 0$ (right derivative at zero) the equations are

$$
\begin{aligned}
x' &= s-dx-kxv,\\
y' &= k_d\int_0^{h_1} f_1(a)x(t-a)v(t-a)\,da-\delta y-pyz,\\
v' &= N_d\delta\int_0^{h_2} f_2(a)y(t-a)\,da-\mu v,\\
z' &= qyz-bz.
\end{aligned}
$$

## Sources

- [Yukihiko Nakata, *Global dynamics of cell mediated immunity in viral infection models with distributed delays* (Section 2) (not read; unverified)](<https://arxiv.org/abs/1008.2518>).
