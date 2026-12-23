# Material-exchange eigenvalue of equal droplets with first-order reactions

Zwicker, Hyman and Jülicher's [effective droplet model with first-order reactions](effective-droplet-model-with-first-order-reactions.md)
treats a binary $A/B$ fluid, with $\phi^A=1-\phi^B$ and volume fraction $\psi=1$ of $B$ inside droplets, in a system of volume $V_s>0$.
Its state is the radii $R_1,\dots,R_N>0$ of $N\ge1$ droplets rich in $B$ and the volume fraction $\phi_0^B$ of $B$
in the background fluid. Reactions convert $A$ to $B$ with rate constant $k_f>0$ and $B$ to $A$ with rate constant
$k_b>0$; $D_B>0$ is the diffusivity of $B$, and $\gamma\beta>0$ combines the surface tension $\gamma$ with the
coefficient $\beta=2/b$ of the source's free energy, so that the volume fraction of $B$ just outside a droplet of
radius $R$ is taken to be $\phi_+^B(R)=\gamma\beta/R$.

We consider the model's $N+1$ ordinary differential equations. The source derives these
equations from a phase-field description for droplets small compared with the length $[D_B/(k_f+k_b)]^{1/2}$ and
for a total droplet volume small compared with $V_s$; this page takes them as the model and states nothing about
the phase-field system.

**Theorem (Zwicker, Hyman and Jülicher 2015, Appendix D).** Let $N\ge2$, and let
$(R_1,\dots,R_N,\phi_0^B)=(\bar R,\dots,\bar R,\bar\phi_0^B)$ with $\bar R>0$ be a stationary point of the model,
that is, a point at which all $N+1$ right-hand sides vanish. Then the Jacobian of the model at this point has the
eigenvalue

$$\lambda=\frac{D_B\gamma\beta}{\bar R^3}-\frac{2k_b}{3}$$

and every nonzero perturbation that leaves $\phi_0^B$ and $\sum_i R_i$ unchanged, along which the droplets only
exchange material, is an eigenvector for it; these perturbations form a space of dimension $N-1$. Consequently all
eigenvalues of this Jacobian have negative real part only if $\lambda<0$. The source's Eq. (19) records that
$\lambda<0$ when $\bar R>R_{\mathrm{stab}}=(3D_B\gamma\beta/(2k_b))^{1/3}$.

The formula for $\lambda$ uses stationarity: on those perturbations the Jacobian acts as multiplication by
$D_B(2\gamma\beta/\bar R^3-\bar\phi_0^B/\bar R^2)-k_b/3$, which the source rewrites as $\lambda$ using the
vanishing of the radius equation at the stationary point.

## Depends on

- [Effective droplet model with first-order reactions](effective-droplet-model-with-first-order-reactions.md)

## Proof depends on

None.

## Sources

- D. Zwicker, A. A. Hyman and F. Jülicher, "Suppression of Ostwald ripening in active emulsions", *Physical Review E*
  92 (2015), 012317, <https://doi.org/10.1103/PhysRevE.92.012317>. Published version: Section II, Eq. (6) (interface
  volume fraction and $\beta$); Section III, the binary-fluid specialization with $\psi=1$, Eqs. (11) and (13)–(14),
  and Eqs. (18)–(19); Appendix D, Eqs. (D1)–(D4), the remark on the eigenspace of (D4b) and the statement that
  a state with several droplets can be stable only if that eigenvalue is negative.
