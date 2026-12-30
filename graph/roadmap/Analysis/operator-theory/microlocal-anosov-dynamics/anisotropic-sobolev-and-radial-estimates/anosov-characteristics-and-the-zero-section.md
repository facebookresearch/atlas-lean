# Anosov characteristics and the zero section

Let $X$ generate a smooth Anosov flow $\varphi_t$ on a closed smooth manifold $M$. Write $p(x,\xi)=\xi(X(x))$ and $\Phi_t=e^{tH_p}$ for its Hamiltonian flow. On the fiber-radial compactification $\overline{T^*M}$, each cotangent fiber has a sphere of directions at infinity: convergence to a boundary point means that the norm tends to infinity and the base point and direction converge. The flow acts by

$$
\Phi_t(x,\xi)=(\varphi_t(x),d\varphi_t(x)^{-T}\xi)
$$

at finite covectors and by the induced action on positive rays at the boundary. Write $\kappa$ for projection of nonzero covectors to their rays. For the splitting into flow, stable and unstable directions $TM=E_0\oplus E_s\oplus E_u$, set $E_s^*=(E_0\oplus E_s)^\perp$ and $E_u^*=(E_0\oplus E_u)^\perp$, where $\perp$ denotes the annihilator. Put $L_s=\kappa(E_s^*\setminus 0)$ and $L_u=\kappa(E_u^*\setminus 0)$.

**Lemma.** Let $V_s,V_u,V_0$ be arbitrary neighborhoods of $L_s,L_u$ and the zero section, respectively, in $\overline{T^*M}$. For every $\rho$ in the closure of $\{p=0\}=E_s^*\oplus E_u^*$, including finite zero covectors and characteristic directions at infinity:

- If $\rho\notin L_s$, then $\Phi_t(\rho)\in V_u\cup V_0$ for some $t\ge 0$.
- If $\rho\notin L_u$, then $\Phi_t(\rho)\in V_s\cup V_0$ for some $t\le 0$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Proof depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Sources

- S. Dyatlov, *Pollicott–Ruelle resolvent and Sobolev regularity*, Pure and Applied Functional Analysis 8 (2023), 187–213, [arXiv:2108.06611v2](https://arxiv.org/abs/2108.06611v2), §§3.1 and 3.2.1, (3.6) and Lemma 3.2 (pp. 12–13 for the dynamics).
- S. Dyatlov and M. Zworski, *Mathematical Theory of Scattering Resonances*, [authors' version 1.0, August 19, 2022](https://math.mit.edu/~dyatlov/res/res_final.pdf), §E.1.3, (E.1.11) and the closed coball model on p. 548 (compactification convention) (not read; unverified).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Annales de l'ENS 49 (2016), 543–577, [arXiv:1306.4203v4](https://arxiv.org/abs/1306.4203v4), §2.3, §3.1 (3.2) and §3.3, proof of Proposition 3.4, Cases 3–4.
