# Global well-posedness of the hybrid Cucker–Smale–chemotaxis system

This page asks whether a hybrid particle model has a solution for all times, and whether that solution is unique. In the model, cells align their velocities as in the Cucker–Smale model and climb the gradient of a chemical signal that they produce. The signal is eliminated through Duhamel's formula.

**Model.** $N$ cells (discrete agents of radius $R$) with positions $\mathbf X_i$ and velocities $\mathbf V_i$ in $\mathbb R^2$, $i=1,\dots,N$, align their velocities as in the Cucker–Smale model and climb the gradient of a continuous chemical signal $f(\mathbf x,t)$ that they produce:

$$\dot{\mathbf V}_i=\frac\beta N\sum_{j=1}^N\frac{\mathbf V_j-\mathbf V_i}{\bigl(1+\|\mathbf X_i-\mathbf X_j\|^2/R^2\bigr)^{\sigma}}+\gamma\nabla f(\mathbf X_i),\qquad \dot{\mathbf X}_i=\mathbf V_i,$$

$$\partial_tf=D\Delta f+g_{\mathbf X}-\eta f,\qquad f(\mathbf x,0)=0.$$

Here $\|\cdot\|$ is the Euclidean norm, $\Delta$ is the Laplacian in $\mathbf x$, and $\nabla f(\mathbf X_i)$ is the spatial gradient of $f$ at $\mathbf X_i$. The initial data are $\mathbf X(0)=\mathbf X_0$ and $\mathbf V(0)=\mathbf V_0$, with $\mathbf X=(\mathbf X_1,\dots,\mathbf X_N)$ and $\mathbf V=(\mathbf V_1,\dots,\mathbf V_N)$. The source is $g_{\mathbf X}(\mathbf x,t)=\xi\sum_j\varphi(|x_1-X_{j1}|)\varphi(|x_2-X_{j2}|)$, with $\mathbf x=(x_1,x_2)$ and $\mathbf X_j=(X_{j1},X_{j2})$, for a nonnegative bounded $\varphi\in C^1_c([-R,R])$. All parameters are positive: $\beta,\gamma,\xi,D,\eta,R,\sigma>0$. The signal is given explicitly by Duhamel's formula

$$f(\mathbf x,t)=\int_0^te^{-\eta(t-\tau)}\int_{\mathbb R^2}\Gamma(\mathbf x-\bar{\mathbf x},t-\tau)\,g_{\mathbf X}(\bar{\mathbf x},\tau)\,d\bar{\mathbf x}\,d\tau,$$

with $\Gamma(\mathbf x,t)=\frac{1}{4\pi Dt}e^{-\|\mathbf x\|^2/(4Dt)}$ the heat kernel on $\mathbb R^2$. So the system is a delay (memory) integro-differential system for the particles alone.

**Theorem.** The particle system with the signal eliminated has a unique local solution (by a contraction argument for the integral formulation) which extends to a unique global solution for all $t\ge0$.

## Expansion

The model was introduced as a minimal version of collective migration in the zebrafish lateral line primordium.

## Sources

- Ezio Di Costanzo, Marta Menci, Eleonora Messina, Roberto Natalini and Antonia Vecchio, "A hybrid mathematical model of collective motion under alignment and chemotaxis", arXiv:1507.02980 (2015), Theorems 1–2 and Proposition 1, <https://doi.org/10.48550/arXiv.1507.02980>.
