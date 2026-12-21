# Horn–Schunck flow as an energy minimizer

Let $\Omega\subset\mathbb R^2$ be a nonempty, bounded, connected open set whose boundary consists of finitely many smooth arcs with nonzero tangent, meeting only at endpoints, with $\Omega$ locally on one side along each arc away from its endpoints. Fix a time $t_0\in\mathbb R$ and a real weight $\alpha>0$. Let the real brightness function $E$ be continuously differentiable on an open neighborhood of $\overline\Omega\times\{t_0\}$. Write $E_x,E_y,E_t$ for its two spatial partial derivatives and its time partial derivative, all evaluated at $(x,y,t_0)$. A real pair $(u,v)$ is admissible if both components are continuous on $\overline\Omega$ and their first and second spatial partial derivatives exist in $\Omega$ and extend continuously to $\overline\Omega$. Its Horn–Schunck energy is

$$\mathcal E(u,v)=\int_\Omega\left((E_xu+E_yv+E_t)^2+\alpha^2\bigl(|\nabla u|^2+|\nabla v|^2\bigr)\right)\,dx\,dy.$$

Here $\nabla f=(\partial_x f,\partial_y f)$, the norm is Euclidean, and the integral is with respect to planar area. A Horn–Schunck flow at time $t_0$ is an admissible pair $(u,v)$ such that $\mathcal E(u,v)\leq\mathcal E(\widetilde u,\widetilde v)$ for every admissible pair $(\widetilde u,\widetilde v)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- B. K. P. Horn and B. G. Schunck, "Determining optical flow", Artificial Intelligence 17(1–3) (1981), 185–203, doi:10.1016/0004-3702(81)90024-2, Section 9, p. 191.
- E. Meinhardt-Llopis, J. Sánchez, and D. Kondermann, "Horn–Schunck optical flow with a multi-scale strategy", Image Processing On Line 3 (2013), 151–172, doi:10.5201/ipol.2013.20, Section 2, equation (5), p. 153.
