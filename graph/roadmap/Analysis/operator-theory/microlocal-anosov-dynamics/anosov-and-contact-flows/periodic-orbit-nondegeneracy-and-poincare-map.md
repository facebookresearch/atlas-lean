# Hyperbolicity and finiteness of periodic orbits for Anosov flows

Every periodic orbit $\gamma$ of a smooth Anosov flow on a closed manifold $M$ is hyperbolic and isolated, with $\det(I - \mathcal{P}_\gamma) \neq 0$ for its linearized Poincaré return map $\mathcal{P}_\gamma$, and for each $T_0 > 0$ there are only finitely many periodic orbits of period at most $T_0$.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with splitting $TM = E_0 \oplus E_s \oplus E_u$ and contraction parameters $C \ge 1$, $\theta > 0$. Let $\gamma$ be a periodic orbit of $\varphi_t$ of period $T > 0$ (not necessarily primitive) through $x \in \gamma$. Define the linearized forward Poincaré return map

$$
\mathcal{P}_\gamma := d\varphi_T(x)\big|_{E_s(x) \oplus E_u(x)} : E_s(x) \oplus E_u(x) \longrightarrow E_s(x) \oplus E_u(x).
$$

**Lemma.** For every periodic orbit $\gamma$ of period $T > 0$:

- $\mathcal{P}_\gamma$ preserves $E_s(x)$ and $E_u(x)$, every eigenvalue $\mu$ of $\mathcal{P}_\gamma|_{E_s(x)}$ satisfies $|\mu| \le e^{-\theta T} < 1$, and every eigenvalue $\mu$ of $\mathcal{P}_\gamma|_{E_u(x)}$ satisfies $|\mu| \ge e^{\theta T} > 1$;
- in particular, $1$ is not an eigenvalue of $\mathcal{P}_\gamma$, so $\det(I - \mathcal{P}_\gamma) \neq 0$ and $\det(I - \mathcal{P}_\gamma^{-1}) \neq 0$, and the conjugacy class of $\mathcal{P}_\gamma$ is independent of the choice of basepoint $x \in \gamma$;
- by the implicit function theorem on a local transverse section at each periodic point, periodic orbits of bounded period are isolated; since $X$ vanishes nowhere on compact $M$, the periods are bounded below by a constant $T_{\min} > 0$, and compactness of $M \times [T_{\min}, T_0]$ implies that for every $T_0 > 0$ there are only finitely many periodic orbits of period at most $T_0$.

## Depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)

## Proof depends on

- [Anosov flow and hyperbolic cotangent splitting](anosov-flow-and-hyperbolic-splitting.md)

## Sources

- A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge University Press, 1995, Proposition 18.1.1 and Corollary 18.1.2, [DOI: 10.1017/CBO9780511809187](https://doi.org/10.1017/CBO9780511809187).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §2.1 and §2.4, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
