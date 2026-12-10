# Well-posedness of the BR signalling model

This page asks whether the nondimensional three-variable ODE model of brassinosteroid (BR) signalling has solutions for all time from every biologically meaningful initial value, and whether those solutions stay in the box of meaningful values.

**Model.** The plant hormone brassinosteroid (BR) binds the receptor BRI1 and displaces the inhibitor BKI1; free BKI1 promotes dephosphorylation of the transcription factor BZR, and dephosphorylated BZR represses BR biosynthesis. With conserved totals of BKI1, BRI1 and BZR, the nondimensional state is $b$ (BR), $k$ (free BKI1, as a fraction of total) and $z$ (dephosphorylated BZR, as a fraction of total):

$$\begin{aligned} \frac{db}{dt}&=\beta_k(\kappa-1+k)k-\beta_b(1-k)b+\frac{1}{1+(\theta_bz)^{h_b}}-b,\\ \frac{dk}{dt}&=\frac1\epsilon\Big(\beta_b(1-k)b-\beta_k(\kappa-1+k)k\Big),\\ \frac{dz}{dt}&=\delta_z(1-z)k-\rho_z\frac{z}{1+(\theta_zk)^{h_z}}, \end{aligned}$$

with $\kappa\ge1$ (ratio of receptor to BKI1 totals), positive rate constants $\beta_k,\beta_b,\theta_b,\epsilon,\delta_z,\rho_z,\theta_z$ and integer Hill exponents $h_b,h_z$. The first term of $db/dt$ and $dk/dt$ is release of BR when BKI1 rebinds the receptor, the second is BR binding; the Hill term is BZR-repressed synthesis.

A parameter set is a tuple $p=(\kappa,\beta_k,\beta_b,\theta_b,\epsilon,\delta_z,\rho_z,\theta_z,h_b,h_z)$ in the parameter space $P\subset[1,\infty)\times\mathbb{R}_+^7\times\mathbb{N}^2$. A solution is global when it is defined for all times $t\ge0$. A set is positively invariant when every solution that starts in it stays in it for all $t\ge0$.

**Theorem.** For every parameter set and every initial value in $M=[0,1+\beta_k\kappa]\times[0,1]^2$ there is a unique global $C^1$ solution, and $M$ is positively invariant.

## Expansion

Invariance of $M$ follows by checking the vector field on each face: at $k=0$ the $k$-equation reduces to $\beta_bb/\epsilon\ge0$, at $k=1$ to $-\beta_k\kappa/\epsilon\le0$, similarly for $z$, and at $b=1+\beta_k\kappa$ the production terms are dominated by decay.

## Sources

- Henry R. Allen, Mariya Ptashnyk, "Mathematical modelling and analysis of the brassinosteroid and gibberellin signalling pathways and their interactions", Journal of Theoretical Biology 432 (2017), 109–131, <https://doi.org/10.1016/j.jtbi.2017.08.013>. Published version of arXiv:1703.07584, cited next; locators there refer to the arXiv version.
- Henry R. Allen, Mariya Ptashnyk, "Mathematical Modelling and Analysis of the Brassinosteroid and Gibberellin Signalling Pathways and their Interactions", arXiv:1703.07584 (2017): Theorem 1 (well-posedness, Appendix 2.1). <https://doi.org/10.48550/arXiv.1703.07584>
