# Planar two-finger frictional force-closure criterion

Two hard-finger frictional point contacts at distinct points $p_1 \ne p_2$ on a planar rigid body achieve planar force closure if and only if either the open segment joining $p_1$ and $p_2$ lies strictly inside both friction cones (compressive grasp), or its outward reversal lies strictly inside both cones (expanding grasp).

Consider a planar rigid body ($d = 3$) with two distinct hard-finger point contacts at $p_1, p_2 \in \mathbb{R}^2$ ($p_1 \ne p_2$), inward unit normals $n_1, n_2 \in \mathbb{R}^2$, and Coulomb friction coefficients $\mu_1, \mu_2 > 0$, so each contact's force cone $\mathcal{FC}_i$ and open interior $\operatorname{int}(\mathcal{FC}_i)$ are

$$
\mathcal{FC}_i = \left\{f \in \mathbb{R}^2 : f^\top n_i \ge \frac{\|f\|_2}{\sqrt{1 + \mu_i^2}}\right\}, \qquad \operatorname{int}(\mathcal{FC}_i) = \left\{f \in \mathbb{R}^2 : f^\top n_i > \frac{\|f\|_2}{\sqrt{1 + \mu_i^2}}\right\}.
$$

Let $d = p_2 - p_1 \ne 0$ be the vector pointing from $p_1$ toward $p_2$.

**Theorem (Nguyen, 1988).** The two-contact planar grasp achieves force closure ($G(\mathcal{FC}_1 \times \mathcal{FC}_2) = \mathbb{R}^3$) if and only if either

$$
d \in \operatorname{int}(\mathcal{FC}_1) \quad \text{and} \quad -d \in \operatorname{int}(\mathcal{FC}_2) \qquad \text{(compressive grasp)},
$$

or

$$
-d \in \operatorname{int}(\mathcal{FC}_1) \quad \text{and} \quad d \in \operatorname{int}(\mathcal{FC}_2) \qquad \text{(expanding internal grasp)}.
$$

**Proof.** By the force-closure theorem, force closure holds iff $\operatorname{rank} G = 3$ and there exist $(f_1, f_2)$ in the interior of $\mathcal{FC}_1 \times \mathcal{FC}_2$ with net force and moment zero: $f_1 + f_2 = 0$ and $p_1 \times f_1 + p_2 \times f_2 = 0$ (where $a \times b = a_x b_y - a_y b_x$). Since $f_2 = -f_1$, the moment equation reduces to $(p_2 - p_1) \times f_2 = 0$, i.e., $d \times f_1 = 0$. Because $f_1 \in \operatorname{int}(\mathcal{FC}_1)$ implies $f_1 \ne 0$, this forces $f_1 = \alpha d$ and $f_2 = -\alpha d$ for some nonzero scalar $\alpha \in \mathbb{R} \setminus \{0\}$. Taking $\alpha > 0$ gives $d \in \operatorname{int}(\mathcal{FC}_1)$ and $-d \in \operatorname{int}(\mathcal{FC}_2)$; taking $\alpha < 0$ gives $-d \in \operatorname{int}(\mathcal{FC}_1)$ and $d \in \operatorname{int}(\mathcal{FC}_2)$. Conversely, whenever either condition holds, $f_1 = \pm d$ and $f_2 = \mp d$ provide a strictly interior zero-wrench force pair; moreover, because $p_1 \ne p_2$, the two contact positions span a nonzero lever arm $d$ and each contact supplies two independent force directions in $\mathbb{R}^2$, so the $3 \times 4$ planar grasp map $G$ has full row rank $3$ (indeed, $(d, p_1 \times d)$, $(d^\perp, p_1 \times d^\perp)$, and $(d^\perp, p_2 \times d^\perp)$ are linearly independent in $\mathbb{R}^3$ because the difference of the last two is $(0, \|d\|_2^2)$ while $d, d^\perp$ span $\mathbb{R}^2$). Thus both conditions of the force-closure theorem hold.

## Depends on

- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Proof depends on

- [Grasp wrench space and force-closure characterization](grasp-wrench-space-and-force-closure-characterization.md)

## Sources

- V.-D. Nguyen, *Constructing Force-Closure Grasps*, International Journal of Robotics Research 7(3) (1988), 3–16, [doi:10.1177/027836498800700301](https://doi.org/10.1177/027836498800700301), force closure of two-finger planar frictional grasps.
- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, [doi:10.1201/9781315136370](https://doi.org/10.1201/9781315136370), Chapter 5, Section 5.3.2, Planar two-finger force-closure criterion, pp. 224–229.
