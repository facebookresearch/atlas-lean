# Energy current for time translations of a scalar field

Let $\phi(t,x)$ be a real $C^2$ field on an open region in the plane, with time $t$ and position $x$. Let $\mathcal L(u,v,w)$ be a $C^2$ first-order Lagrangian density with no explicit time dependence. Evaluate it and its partial derivatives at $(u,v,w)=(\phi,\phi_t,\phi_x)$. Its canonical **time-translation current** is the pair

$$
e=\phi_t\mathcal L_v-\mathcal L,\qquad j=\phi_t\mathcal L_w.
$$

Here $e$ is energy per unit length and $j$ is energy per unit time crossing a point toward increasing $x$. These definitions do not require the field to solve an equation.

## Why time translation gives this pair

Take the infinitesimal shift $\phi(t,x)\mapsto\phi(t+s,x)$ where defined. Its variation per unit $s$ is $Q=\phi_t$. The density changes by the *total* derivative of the composed density: $\delta\mathcal L=\partial_t[\mathcal L(\phi,\phi_t,\phi_x)]$. It is not generally zero. In the language of Noether's theorem, $\delta\mathcal L=\partial_t K^t+\partial_x K^x$ with $(K^t,K^x)=(\mathcal L,0)$.

For any such symmetry with variation $Q$, the product rule separates the field equation from the divergence:

$$
\delta\mathcal L=(\mathcal L_u-\partial_t\mathcal L_v-\partial_x\mathcal L_w)Q
+\partial_t(\mathcal L_vQ)+\partial_x(\mathcal L_wQ).
$$

Subtract the divergence of $K$. The resulting current $(\mathcal L_v Q-K^t,\mathcal L_w Q-K^x)$ has zero divergence **on solutions**. For time translation it is precisely $(e,j)$, and before imposing the equation one has

$$
\partial_t e+\partial_x j=\phi_t(\partial_t\mathcal L_v+\partial_x\mathcal L_w-\mathcal L_u).
$$

This is a local symmetry of the bulk density. Time translation need not preserve a particular boundary drive. Whether energy inside a fixed interval stays constant depends on its two endpoint currents.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Tong, *Classical Field Theory*, [§1.3.1, Eqs. (1.36)–(1.40)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSS1) (symmetry up to a divergence and its current); [§1.3.2, Eqs. (1.41)–(1.44)](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html#SS3.SSS2) (translation convention and current). Here the time coordinate is $t$, not $ct$.
