# 1-parametric and Tikhonov embeddings

This page defines how a given system of ordinary differential equations is placed in a family that depends on an artificial parameter $\varepsilon$, so that the limit $\varepsilon \to 0$ can be studied. It also says when such a family has the slow–fast form of a Tikhonov system.

**Setting.** A **Tikhonov system** with small parameter $\varepsilon > 0$ has slow variables $x$ and fast
variables $z$, which depend on the time $t$:

$$\frac{dx}{dt} = f(x, z, t), \qquad \varepsilon \frac{dz}{dt} = g(x, z, t).$$

This is the **slow–fast form**. In the definition below, $f$ is not the slow right-hand side above. It is instead the right-hand side of a given system $\dot u = f(u)$, where $u \in \mathbb{R}^d$ is the vector of dynamic variables and $\dot u = du/dt$. $F(u; \varepsilon)$ is a right-hand side that depends on $u$ and on a real parameter $\varepsilon$.

**Definition.** A **1-parametric embedding** of $\dot u = f(u)$ is a family $\dot u = F(u; \varepsilon)$ with
$F(u; 1) \equiv f(u)$ for all $u$ in the domain of $f$. It is a **Tikhonov embedding** when it has the slow–fast form above, with $u$ split into slow variables $x$ and fast variables $z$.

Applying the Tikhonov and Anosov theorems to a biochemical model requires choosing such an embedding (which is never unique). It also requires
validating the embedding by checking that solutions converge as $\varepsilon$ decreases toward $0$.

## Sources

- S. West, L. J. Bridge, M. R. H. White, P. Paszek, V. N. Biktashev, "A method of 'speed coefficients' for biochemical model reduction applied to the NF-κB system", Journal of Mathematical Biology (2015), <https://doi.org/10.1007/s00285-014-0775-x> (PMC4311267). Section 2.2, Definition 1.
