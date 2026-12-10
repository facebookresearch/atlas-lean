# Routh–Hurwitz criterion for the BR steady state

This page asks when the steady state of the nondimensional three-variable ODE model of brassinosteroid (BR) signalling is linearly stable, in terms of the coefficients of the characteristic polynomial of its linearization.

**Model.** The plant hormone brassinosteroid (BR) binds the receptor BRI1 and displaces the inhibitor BKI1; free BKI1 promotes dephosphorylation of the transcription factor BZR, and dephosphorylated BZR represses BR biosynthesis. With conserved totals of BKI1, BRI1 and BZR, the nondimensional state is $b$ (BR), $k$ (free BKI1, as a fraction of total) and $z$ (dephosphorylated BZR, as a fraction of total):

$$\begin{aligned} \frac{db}{dt}&=\beta_k(\kappa-1+k)k-\beta_b(1-k)b+\frac{1}{1+(\theta_bz)^{h_b}}-b,\\ \frac{dk}{dt}&=\frac1\epsilon\Big(\beta_b(1-k)b-\beta_k(\kappa-1+k)k\Big),\\ \frac{dz}{dt}&=\delta_z(1-z)k-\rho_z\frac{z}{1+(\theta_zk)^{h_z}}, \end{aligned}$$

with $\kappa\ge1$ (ratio of receptor to BKI1 totals), positive rate constants $\beta_k,\beta_b,\theta_b,\epsilon,\delta_z,\rho_z,\theta_z$ and integer Hill exponents $h_b,h_z$. The first term of $db/dt$ and $dk/dt$ is release of BR when BKI1 rebinds the receptor, the second is BR binding; the Hill term is BZR-repressed synthesis.

The steady state $(b^*,k^*,z^*)$ is the point at which all three right-hand sides vanish. The linearization at it is $\dot x=Jx$, where $J$ is the $3\times3$ Jacobian matrix of the right-hand side evaluated at $(b^*,k^*,z^*)$. Its characteristic polynomial is $\det(\lambda I-J)=\lambda^3+a_2\lambda^2+a_1\lambda+a_0$, which defines the real coefficients $a_2,a_1,a_0$.

**Lemma.** The linearization at the steady state has a cubic characteristic polynomial $\lambda^3+a_2\lambda^2+a_1\lambda+a_0$, and the steady state is linearly stable (all eigenvalues of the linearization have negative real part) exactly when the Routh–Hurwitz conditions $a_2>0$, $a_0>0$, $a_2a_1-a_0>0$ hold; in particular these conditions imply local asymptotic stability. (The converse direction fails for local asymptotic stability as such: on $a_2a_1=a_0$ the linearization has a purely imaginary pair of eigenvalues and does not decide stability.)

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): proof of Theorem 3 and Section 4.1 (cubic characteristic equation of the linearization and linearized stability). <https://doi.org/10.48550/arXiv.1703.07584>
