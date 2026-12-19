# Global well-posedness and spherical invariance of self-attention ODEs

Both the normalized and unnormalized continuous-time self-attention ODEs admit a unique global smooth solution for every initial configuration on $(\mathbb{S}^{d-1})^n$ and preserve unit token norms for all $t \in \mathbb{R}$.

Let $d \ge 2$, $n \ge 2$, $\beta \ge 0$, and $Q, K, V \in \mathbb{R}^{d \times d}$. Consider either the continuous-time self-attention ODE (SA) or the unnormalized self-attention ODE (USA) with initial condition $x(0) = (x_1(0), \dots, x_n(0)) \in (\mathbb{S}^{d-1})^n$.

Then:

1. **Local and global existence and uniqueness.** The right-hand side is $C^\infty$ (hence locally Lipschitz) on $(\mathbb{R}^d)^n$ and tangent to the compact embedded submanifold $(\mathbb{S}^{d-1})^n$, so there exists a unique maximal solution $x : \mathbb{R} \to (\mathbb{R}^d)^n$ defined for all $t \in \mathbb{R}$.
2. **Spherical invariance.** Writing $y_i(t)$ for the unprojected sum in the ODE and setting $r_i(t) = \|x_i(t)\|_2^2 - 1$, one has $\langle x_i, \mathbf{P}_{x_i^\perp}(y_i) \rangle = \langle x_i, y_i \rangle (1 - \|x_i\|_2^2) = -\langle x_i, y_i \rangle r_i$, so $\dot{r}_i(t) = -2\langle x_i(t), y_i(t) \rangle r_i(t)$ with $r_i(0) = 0$. By uniqueness of solutions to this homogeneous linear ODE, $r_i(t) = 0$ and hence $x_i(t) \in \mathbb{S}^{d-1}$ for all $t \in \mathbb{R}$.
3. **Permutation equivariance.** For $Q = K = V = I_d$, the flow commutes with every permutation of token indices (Remark 2.2).

## Depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)

## Proof depends on

- [Continuous-time spherical self-attention ODE](continuous-time-self-attention-ode.md)
- [Picard iterates converge](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-iterates-converge.md)

## Sources

- B. Geshkovski, C. Letrouit, Y. Polyanskiy, and P. Rigollet, *A mathematical perspective on transformers*, Bulletin of the American Mathematical Society 62(3) (2025), 427–479, Section 2.2 and Remark 2.2. <https://doi.org/10.1090/bull/1863>
