# Mean-zero Neumann Green representation

**Lemma (Ivrii, §7.3.3, (7.3.23)–(7.3.25), with normalization (7.1.9)).** Let $n\ge 2$ be an integer and let $D\subset\mathbb R^n$ be a nonempty bounded connected smooth domain with inward unit normal $\nu$. Use the Laplacian $\Delta=\sum_{i=1}^n\partial_{x_i}^2$. Suppose $u\in C^2(\overline D)$ is real-valued, satisfies $\Delta u=f$ in $D$ and $\partial_\nu u=h$ on $\partial D$, and has $\int_D u(x)\,dx=0$. Here $dx$ is Lebesgue volume and $dS_x$ is surface measure on the boundary being integrated over.

Fix $y\in D$. For $x\ne y$, put $r=|x-y|$ and define the free-space kernel for $\Delta$ by

$$
G_0(x,y)=\begin{cases}
(2\pi)^{-1}\log r & n=2,\\
-\dfrac{r^{2-n}}{(n-2)\sigma_n} & n\ge 3,
\end{cases}
$$

where $\sigma_n$ is the surface area of the unit sphere in $\mathbb R^n$. Suppose $g(\cdot,y)\in C^2(\overline D)$ is real-valued and satisfies $\Delta_x g=c$ in $D$ for a real constant $c$ independent of $x$, and $\partial_{\nu_x}g=-\partial_{\nu_x}G_0$ on $\partial D$. The subscript $x$ indicates differentiation in the first variable. With $G=G_0+g$, one has

$$
u(y)=\int_D G(x,y)f(x)\,dx+\int_{\partial D}G(x,y)h(x)\,dS_x.
$$

## Depends on

- [Normal Derivative](../../../../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/normal-derivative.md): take the negative of the outward normal derivative, in the $x$ variable for the kernels.
- [Surface measure on the boundary](../../../../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md): $dS_x$ is the surface measure in the boundary integrals.

## Proof depends on

- [Green's second identity](../../../../../potential-theory/green-s-identities-and-green-s-functions/second-green-identity.md): use inward normals, first with $u$ and $G_0(\cdot,y)$ on the domain with a ball removed, then with $u$ and $g(\cdot,y)$ on $D$.

## Proof

Both branches of the kernel give $\partial_r G_0=\sigma_n^{-1}r^{1-n}$, using $\sigma_2=2\pi$. Thus for $r>0$ the radial Laplacian is

$$
\Delta_xG_0=\partial_r^2G_0+\frac{n-1}{r}\partial_rG_0=\frac{1-n}{\sigma_n}r^{-n}+\frac{n-1}{\sigma_n}r^{-n}=0.
$$

The singularity of $G_0(\cdot,y)$ is integrable: in polar coordinates about $y$ it gives a radial factor $r|\log r|$ when $n=2$ and, up to a constant, $r$ when $n\ge 3$. Since $f=\Delta u$ and $g(\cdot,y)$ are bounded on $D$, both $G_0(\cdot,y)f$ and $G(\cdot,y)f$ are absolutely integrable on $D$.

Take $\varepsilon>0$ so that $\overline{B_\varepsilon(y)}\subset D$, and put $D_\varepsilon=D\setminus\overline{B_\varepsilon(y)}$ and $S_\varepsilon=\partial B_\varepsilon(y)$. On $S_\varepsilon$ the inward normal of $D_\varepsilon$ points away from $y$, so $\partial_{\nu_x}=\partial_r$ there and $\partial_rG_0=\sigma_n^{-1}\varepsilon^{1-n}$. Applying Green's second identity to $u$ and $G_0(\cdot,y)$ on $D_\varepsilon$ gives

$$
\begin{aligned}
0={}&\int_{D_\varepsilon}G_0(x,y)f(x)\,dx\\
&+\int_{\partial D}\bigl(G_0(x,y)h(x)-u(x)\partial_{\nu_x}G_0(x,y)\bigr)\,dS_x\\
&+\int_{S_\varepsilon}\bigl(G_0(x,y)\partial_r u(x)-u(x)\partial_rG_0(x,y)\bigr)\,dS_x.
\end{aligned}
$$

In the last integral, the term with $G_0\partial_r u$ tends to zero: boundedness of $\nabla u$ and the sphere area $\sigma_n\varepsilon^{n-1}$ bound it by a constant times $\varepsilon|\log\varepsilon|$ for $n=2$ and by a constant times $\varepsilon$ for $n\ge 3$. The integral of $u\partial_rG_0$ is the average of $u$ on $S_\varepsilon$, which tends to $u(y)$ by continuity. The volume integral tends to its integral over $D$ by absolute integrability. Letting $\varepsilon\to0^+$ therefore gives

$$
u(y)=\int_D G_0(x,y)f(x)\,dx+\int_{\partial D}\bigl(G_0(x,y)h(x)-u(x)\partial_{\nu_x}G_0(x,y)\bigr)\,dS_x.
$$

Applying Green's second identity to $u$ and $g(\cdot,y)$ on $D$ gives

$$
0=\int_D\bigl(g(x,y)f(x)-cu(x)\bigr)\,dx+\int_{\partial D}\bigl(g(x,y)h(x)-u(x)\partial_{\nu_x}g(x,y)\bigr)\,dS_x.
$$

Adding these two identities cancels the normal derivative terms because $\partial_{\nu_x}(G_0+g)=0$ on $\partial D$. The result is

$$
u(y)=\int_D G(x,y)f(x)\,dx+\int_{\partial D}G(x,y)h(x)\,dS_x-c\int_D u(x)\,dx.
$$

The last term vanishes by the hypothesis $\int_D u(x)\,dx=0$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=273), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §7.3.3, (7.3.23)–(7.3.25) and the identity immediately before (7.3.25), p. 263; §7.1.1, (7.1.9), p. 250; §7.2.1, (7.2.4), p. 251, the punctured-domain calculation (7.2.5)–(7.2.6), p. 252, and Exercise 7.2.1 and Theorem 7.2.1, (7.2.7)–(7.2.8), p. 253; §7.3.2, (7.3.8), p. 261. The sign of the volume correction follows from the inward-normal identity (7.2.4).
