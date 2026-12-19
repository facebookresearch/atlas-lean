# Replicator form of two-species Lotka–Volterra competition

**Lemma (Hofbauer and Sigmund, §2.4, Theorem 3, p. 484, specialized to two-species competition).** Fix positive parameters $r_1,r_2,K_1,K_2,\alpha_{12},\alpha_{21}$. On the simplex $S_3=\{x\in\mathbb R^3:x_i\ge 0,\ x_1+x_2+x_3=1\}$, take the replicator equation $\dot x_i=x_i((Ax)_i-x^\top Ax)$ for $i=1,2,3$, with payoff matrix

$$
A=\begin{pmatrix}
-r_1/K_1 & -r_1\alpha_{12}/K_1 & r_1\\
-r_2\alpha_{21}/K_2 & -r_2/K_2 & r_2\\
0 & 0 & 0
\end{pmatrix}.
$$

The map $x\mapsto(y_1,y_2)=(x_1/x_3,x_2/x_3)$ from the part of $S_3$ with $x_3>0$ onto $\mathbb R_{\ge 0}^2$ carries the oriented replicator orbits onto the oriented orbits of

$$
\begin{aligned}
\dot y_1 &= r_1 y_1\left(1-\frac{y_1+\alpha_{12}y_2}{K_1}\right),\\
\dot y_2 &= r_2 y_2\left(1-\frac{y_2+\alpha_{21}y_1}{K_2}\right).
\end{aligned}
$$

For a general $3\times 3$ payoff matrix $B=(b_{ij})$, Hofbauer and Sigmund (§2.4, Theorem 3 and equation (10), p. 484) show that the same map carries the oriented replicator orbits for $B$ onto the oriented orbits of

$$
\dot y_i=y_i\left((b_{i3}-b_{33})+\sum_{j=1}^2(b_{ij}-b_{3j})y_j\right),\qquad i=1,2.
$$

Taking $B=A$, the zero third row makes the growth terms the last-column entries and the interaction coefficients the first two entries of each of the first two rows. Substituting these entries gives the displayed competition system.

## Depends on

- [Generalized Lotka–Volterra vector field](../../replicator-and-lotka-volterra-equivalence/lv-field.md)

## Sources

- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. 40 (2003), 479–519, §2.2, equation (3), pp. 481–482, and §2.4, Theorem 3 and equation (10), p. 484. <https://doi.org/10.1090/S0273-0979-03-00988-1>
