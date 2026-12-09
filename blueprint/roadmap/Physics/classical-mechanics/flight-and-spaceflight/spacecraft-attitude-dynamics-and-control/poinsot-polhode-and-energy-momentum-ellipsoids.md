# Poinsot polhode and energy–momentum ellipsoids of a torque-free rigid body

Let $0 < I_1 \le I_2 \le I_3$ and $I = \operatorname{diag}(I_1, I_2, I_3)$. For an angular velocity $\omega \in \mathbb{R}^3$ in principal axes, the body angular momentum is $L = I\omega$ and the rotational kinetic energy is $T = \frac{1}{2}\,\omega \cdot L$; in angular-momentum coordinates, the energy of $L$ is $\frac{1}{2}\sum_i L_i^2/I_i$. For every $\omega$: $L = (I_1\omega_1, I_2\omega_2, I_3\omega_3)$, $T = \frac{1}{2}\sum_i L_i^2/I_i = \frac{1}{2}L^\top I^{-1} L$, $T \ge 0$, $\|L\|^2 \ge 0$ and $\|L\|^2 = I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2$, where $\|\cdot\|$ is the Euclidean norm.

Let a three-dimensional `RigidBodyMotion` have its centre of mass at the origin, inertia tensor $I$ about its centre of mass, and orientation entries of class $C^2$ on an open preconnected set $U$ of times, and let its body angular velocity $\omega$ satisfy the torque-free Euler equations $I\dot\omega + \omega \times (I\omega) = 0$ on $U$. Then the rotational kinetic energy and $\|I\omega\|^2$ take the same values at any two times of $U$.

For $r > 0$ and $T > 0$, let the angular-momentum sphere be $\mathcal{S}(r) = \{L \in \mathbb{R}^3 : \|L\|^2 = r^2\}$, the energy ellipsoid $\mathcal{E}(T) = \{L \in \mathbb{R}^3 : L_1^2/I_1 + L_2^2/I_2 + L_3^2/I_3 = 2T\}$, the momentum polhode $\mathcal{P}(r, T) = \mathcal{S}(r) \cap \mathcal{E}(T)$, and the Poinsot polhode its preimage under $I$. Then the Poinsot polhode is $\{\omega : I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2 = r^2 \text{ and } I_1\omega_1^2 + I_2\omega_2^2 + I_3\omega_3^2 = 2T\}$, the energy of every $L$ is $\frac{1}{2}L^\top I^{-1} L$, and $\mathcal{P}(r, T)$ is nonempty if and only if

$$
\frac{r^2}{2 I_3} \le T \le \frac{r^2}{2 I_1}.
$$

For $L \in \mathcal{P}(r, T)$, $T = r^2/(2 I_3)$ if and only if $L$ lies in the eigenspace of $I$ for $I_3$, and $T = r^2/(2 I_1)$ if and only if $L$ lies in the eigenspace of $I$ for $I_1$.

Suppose moreover $I_1 < I_2 < I_3$, let $r > 0$, let $T_c = r^2/(2 I_2)$ be the critical level and $P = \mathcal{P}(r, T_c)$, and let $F(L) = L \times I^{-1}L$ be the torque-free Euler vector field in angular-momentum coordinates. For $\sigma = \pm 1$, let $\Sigma_\sigma$ be the set of $L \in \mathcal{S}(r)$ with $\sqrt{1/I_1 - 1/I_2}\,L_1 = \sigma\sqrt{1/I_2 - 1/I_3}\,L_3$, and, with $a = 1/I_1 - 1/I_2$ and $b = 1/I_2 - 1/I_3$, let $c_\sigma(\theta) = \bigl(r\sqrt{b/(a+b)}\cos\theta,\ r\sin\theta,\ \sigma r\sqrt{a/(a+b)}\cos\theta\bigr)$ for $\theta \in \mathbb{R}$. Then:

- $P = \Sigma_{+1} \cup \Sigma_{-1}$. Each $\Sigma_\sigma$ is the image of $c_\sigma$ and is homeomorphic to a circle, and the points of the Poinsot polhode at level $T_c$ whose angular momentum lies in $\Sigma_\sigma$ form the image of $\theta \mapsto \bigl(c_\sigma(\theta)_1/I_1,\ c_\sigma(\theta)_2/I_2,\ c_\sigma(\theta)_3/I_3\bigr)$.
- $\Sigma_{+1} \cap \Sigma_{-1} = \{(0, r, 0), (0, -r, 0)\}$, and on $P$ the field $F$ vanishes exactly at these two points.
- Every other point $L$ of $P$ lies on an integral curve $\gamma\colon \mathbb{R} \to \mathbb{R}^3$ of $F$ with $\gamma(0) = L$ whose image is the connected component of $L$ in $P \setminus \{(0, r, 0), (0, -r, 0)\}$, and which tends to one of these two points as $t \to -\infty$ and to the other as $t \to +\infty$.
- For the minor axis (the first coordinate) and the major axis (the third coordinate), and each sign, consider the set of $L \in \mathcal{S}(r)$ whose coordinate on that axis has that sign and whose energy is above $T_c$ (minor axis) or below $T_c$ (major axis). Each of these four regions contains the point of $\mathcal{S}(r)$ on its signed axis, where $F$ vanishes; it is relatively open in $\mathcal{S}(r)$ and connected, and it is the connected component, in $\mathcal{S}(r) \setminus P$, of each of its points. The four regions are pairwise disjoint, and their union is $\mathcal{S}(r) \setminus P$.
- For a point $L$ of one of these regions other than its axis point, with energy $T$, the connected component $C$ of $L$ in $\mathcal{P}(r, T)$ is compact, lies in the region and is homeomorphic to a circle. It encircles the region's axis: each open ray from the origin in the plane of the other two coordinates contains the projection of exactly one point of $C$. It is the image of an integral curve $\gamma\colon \mathbb{R} \to \mathbb{R}^3$ of $F$ with $\gamma(0) = L$, and every such integral curve has image $C$ and is periodic with some positive period.

## Background

- [Global existence of torque-free rigid-body attitude motion](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/torque-free-rigid-body-motion/global-existence-of-torque-free-rigid-body-attitude-motion.md): global existence and invariance of torque-free solutions

## Sources

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Chapter 6, Section 29 (Poinsot geometric description of rigid-body motion).
- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 3.3.3 (Polhode and energy–momentum ellipsoids).
