# Asymptotic flocking of the linearized hybrid system

This page asks where the particles' positions and velocities go as time tends to infinity. The setting is the hybrid Cucker–Smale–chemotaxis particle model with a ball-indicator chemical source, linearized around configurations in which all particles coincide.

**Model.** $N$ cells (discrete agents of radius $R$) with positions $\mathbf X_i$ and velocities $\mathbf V_i$ in $\mathbb R^2$, $i=1,\dots,N$, align their velocities as in the Cucker–Smale model and climb the gradient of a continuous chemical signal $f(\mathbf x,t)$ that they produce:

$$\dot{\mathbf V}_i=\frac\beta N\sum_{j=1}^N\frac{\mathbf V_j-\mathbf V_i}{\bigl(1+\|\mathbf X_i-\mathbf X_j\|^2/R^2\bigr)^{\sigma}}+\gamma\nabla f(\mathbf X_i),\qquad \dot{\mathbf X}_i=\mathbf V_i,$$

$$\partial_tf=D\Delta f+g_{\mathbf X}-\eta f,\qquad f(\mathbf x,0)=0.$$

Here $\|\cdot\|$ is the Euclidean norm, and $\beta,\gamma,\xi,D,\eta,R,\sigma>0$. The source is the ball indicator $g_{\mathbf X}=\xi\sum_j\chi_{B(\mathbf X_j,R)}$, $\xi>0$, with $B(\mathbf X_j,R)=\{\mathbf x:\|\mathbf x-\mathbf X_j\|\le R\}$. The indicator $\chi_{B}$ is $1$ on $B$ and $0$ outside it.

**Linearization.** Linearize around coinciding positions. The alignment weight is replaced by $1$. The chemotactic force is replaced by $-\int_0^t\bar C(t-\tau)\sum_j\bigl(\mathbf X_i(t)-\mathbf X_j(\tau)\bigr)d\tau$ with the memory kernel

$$\bar C(s)=\frac{\pi R^2\,C(s)\,e^{-R^2/(4sD)}}{2sD},\qquad C(s)=\frac{\gamma\xi\,e^{-\eta s}}{4\pi sD}.$$

The linear system is therefore

$$\dot{\mathbf V}_i=\frac\beta N\sum_{j=1}^N(\mathbf V_j-\mathbf V_i)-\int_0^t\bar C(t-\tau)\sum_{j=1}^N\bigl(\mathbf X_i(t)-\mathbf X_j(\tau)\bigr)d\tau,\qquad \dot{\mathbf X}_i=\mathbf V_i.$$

The centre of mass has position $\mathbf X_{\mathrm{CM}}(t)=\frac1N\sum_{i=1}^N\mathbf X_i(t)$ and velocity $\mathbf V_{\mathrm{CM}}(t)=\frac1N\sum_{i=1}^N\mathbf V_i(t)$. The proof uses $\beta>0$ and $\gamma\xi,\eta,D,R>0$.

**Theorem.** For this linear system, all particles converge as $t\to\infty$ to a common velocity and a common position (their centre of mass), and the centre-of-mass velocity tends to zero.

## Expansion

Alignment alone (Cucker–Smale) yields velocity consensus but not spatial aggregation. The self-generated signal adds a delayed attraction towards where other cells were in the past. In the linearized system, the attraction acts like a damped spring towards past positions of the group, which both pulls particles together and slows the centre of mass.

## Sources

- Ezio Di Costanzo, Marta Menci, Eleonora Messina, Roberto Natalini and Antonia Vecchio, "A hybrid mathematical model of collective motion under alignment and chemotaxis", arXiv:1507.02980 (2015), Section 5, Theorem 3, <https://doi.org/10.48550/arXiv.1507.02980>.
