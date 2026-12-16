# Stommel barotropic wind-driven gyre equation

Let $B=[0,L_x]\times[0,L_y]$, with $L_x,L_y,H,\rho_0,\beta>0$, constant depth $H$, eastward $x$ and northward $y$. Let the wind stress $\tau$ be smooth on $B$ with zero vertical component there. Take coordinate derivatives within the corresponding closed intervals. Write $c=\partial_x\tau^y-\partial_y\tau^x$, $A_r\psi=r(\partial_{xx}\psi+\partial_{yy}\psi)+\beta\partial_x\psi$, and $T=(-\partial_y\psi,\partial_x\psi,0)$ for the depth-integrated transport.

The Stommel solution predicate $S(r,\psi)$ holds exactly when $r\geq0$, $\psi$ is $C^2$ on $B$, $A_r\psi=c/\rho_0$ in its interior, and $\psi=0$ on all four walls. For $r>0$, every solution has zero normal transport on each wall. For every fixed $\psi$ and interior point $p$, $A_r\psi(p)\to\beta\partial_x\psi(p)$ as $r\downarrow0$. If $S(0,\psi)$, then $\beta T_y=c/\rho_0$ and $T_y=c/(\rho_0\beta)$ in the interior.

More generally, if $\psi$ is $C^2$ on $B$, satisfies $\beta\partial_x\psi=c/\rho_0$ in the interior and vanishes on the east and west walls, then $\int_0^{L_x}c(x,y)\,dx=0$ for every $y\in[0,L_y]$. This last implication needs no condition on the north or south wall.

## Sources

- H. Stommel, *The westward intensification of wind-driven ocean currents*, Trans. AGU 29(2) (1948), 202–206, [DOI:10.1029/TR029i002p00202](https://doi.org/10.1029/TR029i002p00202).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 19.1, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 5.5, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
