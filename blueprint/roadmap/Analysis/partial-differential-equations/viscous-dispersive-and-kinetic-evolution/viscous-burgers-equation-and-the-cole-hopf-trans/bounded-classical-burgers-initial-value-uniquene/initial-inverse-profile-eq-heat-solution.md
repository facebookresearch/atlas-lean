# Initial-time inverse normalization gives the heat evolution

Let $\nu>0$ and $T\ge0$. Assume $u:[0,\infty)\times\mathbb R\to\mathbb R$ is jointly continuous, jointly $C^2$ at positive times, satisfies $u_t+uu_x=\nu u_{xx}$ for every positive time and spatial point, and is uniformly bounded on $[0,T]\times\mathbb R$.

For each spatial anchor $a$, set $M_a(t)=\int_a^{a+1}(a+1-y)u(t,y)\,dy$ and
$R_a(t)=(4\nu)^{-1}\int_a^{a+1}u(t,y)^2\,dy-(u(t,a+1)-u(t,a))/2$.
The initial-time normalization is $N_a(t)=(M_a(t)-M_a(0))/(2\nu)+\int_0^t R_a(s)\,ds$.
For every $0\le t\le T$ and $x\in\mathbb R$, the inverse profile
$\exp(N_a(t)-(2\nu)^{-1}\int_a^x u(t,y)\,dy)$ equals $P_{\nu t}\phi_0(x)$,
where $\phi_0(x)=\exp(-(2\nu)^{-1}\int_a^x u(0,y)\,dy)$.

Here $P_s$ solves $\phi_s=\phi_{xx}$ by convolution with
$(4\pi s)^{-1/2}\exp(-x^2/(4s))$ for $s>0$, and $P_0$ is the identity.
