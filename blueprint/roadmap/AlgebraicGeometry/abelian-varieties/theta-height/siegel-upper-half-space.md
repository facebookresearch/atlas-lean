# Siegel upper half space and Siegel's fundamental domain

Let $g \ge 1$ be an integer. The **Siegel upper half space** $\mathfrak{S}_g$ is the set of
symmetric $g \times g$ complex matrices $\tau = X + iY$, with $X$ and $Y$ real, whose imaginary part
$Y = \operatorname{Im} \tau$ is positive definite. The group $\operatorname{Sp}_{2g}(\mathbb{Z})$ of
integral $2g \times 2g$ matrices $\gamma$ with ${}^t\gamma J \gamma = J$, where
$J = \begin{pmatrix} 0 & 1_g \\ -1_g & 0 \end{pmatrix}$, acts on $\mathfrak{S}_g$ by

$$\gamma \cdot \tau = (\alpha \tau + \beta)(\lambda \tau + \mu)^{-1}, \qquad \gamma =
\begin{pmatrix} \alpha & \beta \\ \lambda & \mu \end{pmatrix},$$

with $\alpha, \beta, \lambda, \mu$ the $g \times g$ blocks of $\gamma$.

**Siegel's fundamental domain** $\mathfrak{F}_g$ is the set of $\tau = (\tau_{i,j})_{1 \le i, j \le
g} \in \mathfrak{S}_g$ such that:

1. (S. 1) $\det(\operatorname{Im}(\gamma \cdot \tau)) \le \det(\operatorname{Im} \tau)$ for every
   $\gamma \in \operatorname{Sp}_{2g}(\mathbb{Z})$;
2. (S. 2) $|\operatorname{Re}(\tau_{i,j})| \le \frac{1}{2}$ for all $(i, j) \in \{1, \dots, g\}^2$;
3. (S. 3) for every $k \in \{1, \dots, g\}$ and every $\xi \in \mathbb{Z}^g$ with
   $\gcd(\xi_k, \dots, \xi_g) = 1$, ${}^t\xi \, (\operatorname{Im} \tau) \, \xi \ge
   \operatorname{Im}(\tau_{k,k})$, and $\operatorname{Im}(\tau_{k,k+1}) \ge 0$ for every
   $k \in \{1, \dots, g - 1\}$.

Pazuki calls $\mathfrak{F}_g$ the usual fundamental domain of $\mathfrak{S}_g$ and recalls that it is
characterized by S. 1–S. 3, which this page takes as its definition. Condition S. 1 says that
$\det(\operatorname{Im} \tau)$ is the largest value of $\det(\operatorname{Im} \tau')$ for $\tau'$
in the orbit of $\tau$; so two points of $\mathfrak{F}_g$ in the same orbit have the same
$\det(\operatorname{Im} \tau)$. For $g = 1$, where $\operatorname{Sp}_2(\mathbb{Z}) =
\operatorname{SL}_2(\mathbb{Z})$, condition S. 3 holds for every $\tau$ (its only vectors are
$\xi = \pm 1$), and $\mathfrak{F}_1$ is the set of $\tau$ in the upper half plane with
$|\operatorname{Re} \tau| \le \frac{1}{2}$ and $\operatorname{Im}(\gamma \cdot \tau) \le
\operatorname{Im} \tau$ for all $\gamma \in \operatorname{SL}_2(\mathbb{Z})$.

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: §2.1, pp. 24–25 (the Siegel upper half space
  $\mathfrak{S}_g$, the action $\gamma \cdot \tau$, and the properties S. 1–S. 3 of $\mathfrak{F}_g$);
  the numbering agrees with arXiv:0907.1458v2.
- J.-I. Igusa, *Theta functions*, Grundlehren 194, Springer, 1972, Chapter V, §4, as cited by
  Pazuki, p. 25, for the fundamental domain.
