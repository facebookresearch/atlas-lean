# Convexity of the Floquet eigenvalue in death and birth rates

**Setting.** Fix $I\ge1$ phases and a period $T>0$. Coefficients $(B,d)$ are death rates $d_i(t,x)$ and birth or transition rates $B_{j\to i}(t,x)$ from phase $j$ to phase $i$, for time $t\in\mathbb R$ and age $x\ge0$. They are periodic and nonnegative when, at every age $x\ge0$, each rate is nonnegative and $T$-periodic in $t$. They are the coefficients of the renewal system

$$\partial_tn_i+\partial_xn_i+d_i(t,x)\,n_i=0,\qquad n_i(t,0)=\sum_j\int_0^\infty B_{j\to i}(t,x)\,n_j(t,x)\,dx.$$

A level $\mu$ is admissible for $(B,d)$ when some $\varphi=(\varphi_i)$ is a positive periodic adjoint sub-eigenfunction: each $(t,x)\mapsto\varphi_i(t,x)$ is continuously differentiable on $\mathbb R\times[0,\infty)$ and $T$-periodic in $t$, and for all $t$ and all $x\ge0$, $\varphi_i(t,x)>0$ and

$$-\partial_t\varphi_i(t,x)-\partial_x\varphi_i(t,x)+\bigl(d_i(t,x)+\mu\bigr)\varphi_i(t,x)\ \ge\ \sum_jB_{i\to j}(t,x)\,\varphi_j(t,0),$$

with the age derivative taken within $[0,\infty)$. The Floquet value $\lambda_F$ of $(B,d)$ is the infimum of its admissible levels (a periodic Collatz–Wielandt characterization; no eigenelements are assumed). It is finite when the admissible levels form a nonempty set that is bounded below. For coefficients that do not depend on time, the Perron value $\lambda_P$ is defined in the same way from time-independent $\psi_i$, continuously differentiable on $[0,\infty)$, with the rates read at $t=0$. It is finite under the same condition.

**Theorem.** Let $(B^1,d^1)$ and $(B^2,d^2)$ be periodic nonnegative coefficients with finite Floquet values $\lambda_F^1$ and $\lambda_F^2$, and let $\theta\in[0,1]$. Define

$$d_i^\theta=\theta d_i^1+(1-\theta)d_i^2,\qquad B_{j\to i}^\theta=(B_{j\to i}^1)^\theta(B_{j\to i}^2)^{1-\theta}\quad(0^0=1).$$

If the Floquet value $\lambda_F^\theta$ of $(B^\theta,d^\theta)$ is finite, then

$$\lambda_F^\theta\le\theta\lambda_F^1+(1-\theta)\lambda_F^2 .$$

**Averaged comparisons.** Let $(B,d)$ be periodic nonnegative coefficients with finite Floquet value $\lambda_F$, such that $d_i(\cdot,x)$ and $B_{j\to i}(\cdot,x)$ are integrable on $[0,T]$ for every $x\ge0$.

- Replace each death rate by its time mean $T^{-1}\int_0^Td_i(t,x)\,dt$ and each birth rate by its geometric time mean $\exp\bigl(T^{-1}\int_0^T\log B_{j\to i}(t,x)\,dt\bigr)$. The geometric mean is read as $0$ when $B_{j\to i}(\cdot,x)$ vanishes on a set of positive measure or $\log B_{j\to i}(\cdot,x)$ is not integrable on $[0,T]$. If the Perron value $\lambda_g$ of these time-independent coefficients is finite, then $\lambda_g\le\lambda_F$.
- If moreover $B_{j\to i}(t,x)=B_{j\to i}(0,x)$ for all $t$ and all $x\ge0$, replace every rate by its time mean $T^{-1}\int_0^T(\cdot)\,dt$. If the Perron value $\lambda_P$ of these coefficients is finite, then $\lambda_P\le\lambda_F$.

## Sources

- Jean Clairambault, Stéphane Gaubert, Thomas Lepoutre, "Circadian rhythm and cell population growth", arXiv:1006.3459 (2010), Section 3 (age-structured renewal system, averaged-coefficient comparisons), Theorem 1 and the section "Proof of the convexity result", <https://doi.org/10.48550/arXiv.1006.3459>.
