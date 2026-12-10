# Speed bounds and scaling, broken ratchet Model I

How fast does a protein thread through a membrane pore when the ratcheting molecules that block its backward diffusion can dissociate? This page treats the long-time speed of the broken Brownian ratchet (Model I) and how that speed depends on the binding rate and the dissociation rate.

**Model I (broken Brownian ratchet).** A protein threading through a membrane pore is modelled by the translocated length $X_t$, which performs a Brownian motion, started at $X_0=x_0\ge0$, reflected at a moving lower boundary $R_t\le X_t$ with $R_0=0$. Ratcheting molecules bind to the already-translocated part at rate $\gamma\,dx\,dt$ ($\gamma>0$) at each position $x\le X_t$, and each stays bound for an independent $\mathrm{Exp}(\delta)$ time, that is, an exponentially distributed time with rate $\delta$ ($\delta\ge0$ is the dissociation rate). At time $0$ one molecule is bound at position $0$. $R_t$ is the position of the bound molecule closest to $X_t$, which blocks backward diffusion.

For the model with binding rate $\gamma$ and dissociation rate $\delta$, write $\underline a_{\gamma,\delta}:=\liminf_{t\to\infty}X_t/t$ and $\overline a_{\gamma,\delta}:=\limsup_{t\to\infty}X_t/t$, and let $a_{\gamma,\delta}$ stand for either of these two limits.

**Theorem (positive speed and scaling).** There are constants $0<c\le C<\infty$, with $c$ depending on $\gamma,\delta$ and $C$ only on $\gamma$, such that almost surely

$$c\le\liminf_{t\to\infty}\frac{X_t}{t}\le\limsup_{t\to\infty}\frac{X_t}{t}\le C,$$

and both limits satisfy the scaling relation $a_{\gamma,\delta}=\gamma^{1/3}a_{1,\delta/\gamma^{2/3}}$. In particular, translocation has positive speed however large the dissociation rate is.

## Expansion

Brownian scaling combined with the binding intensity per unit length and time gives the $\gamma^{1/3}$ law: rescaling space by $\gamma^{-1/3}$ and time by $\gamma^{-2/3}$ maps rate $\gamma$ to rate $1$ and $\delta$ to $\delta/\gamma^{2/3}$. Positivity of the speed follows from a renewal (cumulative process) argument: between boundary changes the gap $X_t-R_t$ is a reflected Brownian motion, and a new molecule binds in the gap at rate $\gamma(X_t-R_t)$.

## Sources

- A. Depperschmidt, N. Ketterer, P. Pfaffelhuber, "Realistic extensions of a Brownian ratchet for protein translocation", arXiv:1107.5219: Section 2, theorem "Speed of the broken Brownian ratchet, Model I". <https://doi.org/10.48550/arXiv.1107.5219> Published version: Journal of Mathematical Biology (2012), as *A Brownian ratchet for protein translocation including dissociation of ratcheting molecules*, <https://doi.org/10.1007/s00285-012-0519-8>.
