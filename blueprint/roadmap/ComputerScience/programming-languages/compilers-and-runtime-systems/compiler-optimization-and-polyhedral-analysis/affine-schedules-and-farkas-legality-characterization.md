# Legal affine schedules and Feautrier's Farkas characterization

An affine schedule assigns a logical execution date to each statement instance so that every dependence runs forward in time; by the affine form of Farkas's lemma, validity over each convex rational component of a dependence polyhedron reduces to a finite system of linear constraints on the schedule coefficients.

In an [affine loop nest](affine-loop-nests-and-iteration-domains.md) with parameter vector $\vec{p} \in \mathbb{Z}^q$, a one-dimensional *affine schedule* assigns each statement $S \in \mathcal{S}$ an affine function

$$
\theta_S(\vec{i}, \vec{p}) = \vec{\tau}_S \cdot \vec{i} + \vec{\sigma}_S \cdot \vec{p} + \gamma_S.
$$

Decomposing each [dependence polyhedron](array-data-dependence-and-distance-vectors.md) $\mathcal{P}_{S,T}$ by loop level into its finite union of convex pieces $\mathcal{P}_{S,T}^{(\ell)}$, the schedule $\theta$ is *legally valid* if for every dependent triple $x = (\vec{i}, \vec{j}, \vec{p})$ in every convex piece $\mathcal{P}_{S,T}^{(\ell)}$,

$$
\Delta_{S,T}(\vec{i}, \vec{j}, \vec{p}) := \theta_T(\vec{j}, \vec{p}) - \theta_S(\vec{i}, \vec{p}) \ge 1
$$

(or $\ge 0$ for weakly valid schedules of multidimensional components).

**Theorem (Affine Form of Farkas's Lemma for Polyhedral Scheduling — Feautrier).** Let $\mathcal{P} = \{x \in \mathbb{R}^m : M x + b \ge 0\}$ be a nonempty rational polyhedron defined by $r$ affine inequalities. An affine function $\psi(x) = c^\top x + c_0$ satisfies $\psi(x) \ge 0$ for all $x \in \mathcal{P}$ if and only if there exist nonnegative Farkas multipliers $\lambda_0 \ge 0$ and $\vec{\lambda} \in \mathbb{R}_{\ge 0}^r$ such that the identity

$$
\psi(x) \equiv \lambda_0 + \vec{\lambda}^\top (M x + b)
$$

holds identically for all $x \in \mathbb{R}^m$ (equivalently $c^\top = \vec{\lambda}^\top M$ and $c_0 = \lambda_0 + \vec{\lambda}^\top b$). Applied to $\psi(x) = \theta_T(j, p) - \theta_S(i, p) - 1$ over the joint variable vector $x = (\vec{i}, \vec{j}, \vec{p})$ on the rational relaxation of each nonempty convex component $\mathcal{P}_{S,T}^{(\ell)}$, existence of nonnegative Farkas multipliers is necessary and sufficient for validity on that rational polyhedron, and sufficient for validity on all integer points of $\mathcal{P}_{S,T}^{(\ell)}$.

## Proof sketch

If $\psi(x) = \lambda_0 + \vec{\lambda}^\top(M x + b)$ with $\lambda_0 \ge 0$ and $\vec{\lambda} \ge \vec{0}$, then every $x \in \mathcal{P}$ has $M x + b \ge 0$, so $\psi(x) \ge \lambda_0 \ge 0$. Conversely, if $\psi(x) \ge 0$ on the nonempty polyhedron $\mathcal{P}$, then the linear program $\min\{c^\top x + c_0 : M x \ge -b\}$ is feasible and bounded below by $0$; by strong linear-programming duality (equivalently, [Farkas's lemma for linear rational inequalities](../../../formal-verification/smt-and-program-synthesis/satisfiability-modulo-theories/part-02/farkas-certificates-for-linear-rational.md)), there exists $\vec{\lambda} \ge \vec{0}$ with $M^\top \vec{\lambda} = c$ and $-b^\top \vec{\lambda} + c_0 \ge 0$. Setting $\lambda_0 = c_0 - \vec{\lambda}^\top b \ge 0$ gives the identity. Because the integer points of each convex component $\mathcal{P}_{S,T}^{(\ell)}$ lie inside its rational relaxation, the resulting linear constraint system is sound (and exact on integral polyhedra).

## Depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Farkas certificates for linear rational inequalities](../../../formal-verification/smt-and-program-synthesis/satisfiability-modulo-theories/part-02/farkas-certificates-for-linear-rational.md)

## Proof depends on

- [Array data dependence, dependence polyhedra, and distance vectors](array-data-dependence-and-distance-vectors.md)
- [Farkas certificates for linear rational inequalities](../../../formal-verification/smt-and-program-synthesis/satisfiability-modulo-theories/part-02/farkas-certificates-for-linear-rational.md)

## Sources

- P. Feautrier, "Some Efficient Solutions to the Affine Scheduling Problem. I. One-Dimensional Time", *International Journal of Parallel Programming* 21(5):313–347, 1992, [doi:10.1007/BF01407835](https://doi.org/10.1007/BF01407835), Section 3.1, Theorem 1 (Affine Form of Farkas's Lemma) and Section 4.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Corollary 7.1h.
