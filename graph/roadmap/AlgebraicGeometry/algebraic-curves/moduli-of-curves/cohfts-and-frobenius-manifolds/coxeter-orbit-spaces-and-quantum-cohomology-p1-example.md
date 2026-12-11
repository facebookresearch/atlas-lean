# Coxeter orbit spaces and quantum cohomology of $\mathbb{P}^1$ as Frobenius manifolds

Finite Coxeter orbit spaces $\mathbb{C}^N / W$ (Saito's flat structures) and the quantum cohomology $QH^*(\mathbb{P}^1)$ provide the canonical polynomial and exponential families of semisimple Frobenius manifolds, connecting directly to the KdV, $r$-KdV, and extended Toda hierarchies.

1. **Saito–Dubrovin polynomial Frobenius manifolds on $\mathbb{C}^N / W$**: for any irreducible finite Coxeter group $W$ acting on $\mathbb{C}^N$ with Coxeter number $h$ and degrees $d_1 \le \dots \le d_N = h$, the orbit space $M_W = \mathbb{C}^N / W$ carries a unique (up to scaling) semisimple polynomial Frobenius manifold structure of conformal charge $d = 1 - \frac{2}{h}$, whose intersection form is the contravariant Euclidean metric pushed forward to $\mathbb{C}^N / W$ and whose flat metric is the Saito flat metric.
   - For $W = A_1$ ($N = 1, h = 2, d = 0$): $F(t) = \frac{1}{6} t^3$, whose Dubrovin–Zhang hierarchy is the KdV hierarchy of the Witten–Kontsevich theorem;
   - For $W = A_{r-1}$ ($N = r - 1, h = r, d = 1 - \frac{2}{r}$): $M_{A_{r-1}}$ is the unfolding space of the $A_{r-1}$ singularity $z^r + a_{r-2} z^{r-2} + \dots + a_0$, coinciding with the genus-$0$ Frobenius manifold of Witten's $r$-spin theory and the $r$-th Gel'fand–Dikii hierarchy.

2. **Quantum cohomology of $\mathbb{P}^1$ and the extended Toda hierarchy**: on $V = H^*(\mathbb{P}^1, \mathbb{C}) = \mathbb{C} \mathbf{1} \oplus \mathbb{C} \omega$ with flat coordinates $(t^1, t^2)$ and Poincaré pairing $\eta = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, the genus-$0$ Gromov–Witten prepotential is

$$F(t^1, t^2) = \frac{1}{2} (t^1)^2 t^2 + e^{t^2},$$

with flat identity $e = \partial_{t^1}$ and Euler vector field $E = t^1 \partial_{t^1} + 2 \partial_{t^2}$ ($d = 1$). It is everywhere semisimple with canonical coordinates $u_\pm = t^1 \pm 2 e^{t^2/2}$, and its Dubrovin–Zhang integrable hierarchy is the **extended Toda lattice hierarchy** (Getzler 2001; Carlet–Dubrovin–Zhang 2004; Okounkov–Pandharipande 2006).

## Depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Dubrovin–Zhang integrable hierarchy and polynomiality for semisimple Frobenius manifolds](dubrovin-zhang-hierarchy-for-semisimple-frobenius-manifolds.md)

## Proof depends on

- [Dubrovin Frobenius manifold](dubrovin-frobenius-manifold.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Dubrovin–Zhang integrable hierarchy and polynomiality for semisimple Frobenius manifolds](dubrovin-zhang-hierarchy-for-semisimple-frobenius-manifolds.md)

## Sources

- B. Dubrovin, *Geometry of 2D topological field theories*, Lecture Notes in Mathematics 1620, Springer, 1996, Lecture 4, Theorem 4.10 and Example 1.3, pp. 139–142 and 245–253, [https://doi.org/10.1007/BFb0094793](https://doi.org/10.1007/BFb0094793).
- K. Saito, *Period mapping associated to a primitive form*, Publ. Res. Inst. Math. Sci. 19 (1983), §3, pp. 1231–1264, [https://doi.org/10.2977/prims/1195182028](https://doi.org/10.2977/prims/1195182028).
- G. Carlet, B. Dubrovin, and Y. Zhang, *The extended Toda hierarchy*, Mosc. Math. J. 4 (2004), §1–§4, pp. 313–332, [https://doi.org/10.17323/1609-4514-2004-4-2-313-332](https://doi.org/10.17323/1609-4514-2004-4-2-313-332).
- A. Okounkov and R. Pandharipande, *The equivariant Gromov–Witten theory of $\mathbb{P}^1$*, Ann. of Math. (2) 163 (2006), Theorem 1, pp. 561–605, [https://doi.org/10.4007/annals.2006.163.561](https://doi.org/10.4007/annals.2006.163.561).
