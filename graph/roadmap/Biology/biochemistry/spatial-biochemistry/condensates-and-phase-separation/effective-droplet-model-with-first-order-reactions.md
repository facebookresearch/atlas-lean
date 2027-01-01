# Effective droplet model with first-order reactions

Consider a binary fluid of volume $V_s>0$ with volume fractions $\phi^A=1-\phi^B$ and $\phi^B$.
Inside each droplet the volume fraction of $B$ is $\psi=1$. The state consists of the radii
$R_1,\ldots,R_N>0$ of $N\ge 1$ droplets and the volume fraction $\phi_0^B$ of $B$ in the background fluid.
The first-order reactions $A\to B$ and $B\to A$ have rate constants $k_f>0$ and $k_b>0$, respectively.

Let $D_B>0$ be the diffusivity of $B$. Write $\gamma$ for the surface tension and $\beta=2/b$ for the
coefficient determined by the free-energy parameter $b$, with $\gamma\beta>0$. The volume fraction of $B$
just outside a droplet of radius $R>0$ and the outward flux of $B$ from droplet $i$ are

$$
\phi_+^B(R)=\frac{\gamma\beta}{R},\qquad
J_i=4\pi R_i D_B\bigl(\phi_+^B(R_i)-\phi_0^B\bigr).
$$

The *effective droplet model* specifies the rates of change of the state with time $t$ by

$$
\begin{aligned}
\frac{dR_i}{dt} &= D_B\left(\frac{\phi_0^B}{R_i}-\frac{\gamma\beta}{R_i^2}\right)
  -\frac{k_b R_i}{3} && (i=1,\ldots,N),\\
\frac{d\phi_0^B}{dt} &= k_f(1-\phi_0^B)-k_b\phi_0^B+\frac{1}{V_s}\sum_{i=1}^N J_i.
\end{aligned}
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Zwicker, A. A. Hyman and F. Jülicher, "Suppression of Ostwald ripening in active emulsions", *Physical Review E*
  92 (2015), 012317, <https://doi.org/10.1103/PhysRevE.92.012317>. Published version: Section II, Eq. (6) (interface
  volume fraction and $\beta$); Section III, the binary-fluid specialization with $\psi=1$, Eqs. (11) and (13)–(14).
