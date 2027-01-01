# Generic $4n - 4$ injectivity bound for complex phase retrieval

In complex dimension $n \ge 2$, a generic family of $m \ge 4n - 4$ measurement vectors in $\mathbb{C}^n$ is injective for complex phase retrieval modulo global phase, settling the $4n - 4$ sufficiency conjecture via projective algebraic geometry; the bound $4n - 4$ is sharp whenever $n = 2^k + 1$.

Let $n \ge 2$ and let $m \ge 4n - 4$. Consider the parameter space $(\mathbb{C}^n)^m$ of $m$-tuples $\Phi = (f_1, \dots, f_m)$ of measurement vectors in $\mathbb{C}^n$.

1. **Generic $4n - 4$ sufficiency (Conca–Edidin–Hering–Vinzant).** Identifying $(\mathbb{C}^n)^m \cong \mathbb{C}^{n \times m}$ with $(\mathbb{R}^{n \times m})^2$, there exists a nonempty Zariski-open subset of $(\mathbb{R}^{n \times m})^2$ (hence open and dense in the Euclidean topology, of full Lebesgue measure) on which every frame $\Phi = (f_1, \dots, f_m)$ does complex phase retrieval: $|\langle x, f_j \rangle| = |\langle y, f_j \rangle|$ for all $j = 1, \dots, m$ implies $x = e^{i\theta} y$ for some $\theta \in \mathbb{R}$.
2. **Sharpness and dimension dependence.** For $n = 2^k + 1$ ($k \ge 0$), no family of fewer than $4n - 4$ vectors in $\mathbb{C}^n$ can do complex phase retrieval (Conca–Edidin–Hering–Vinzant, Proposition 5.4, by an algebro-geometric argument: the variety of $n \times n$ matrices of rank at most $2$ has odd degree when $n = 2^k + 1$; the topological bound of Heinosaari–Mazzarella–Wolf excludes $m \le 4n - 6$ here, a weaker conclusion). For $n = 4$, however, there exist explicit injective frames of size $m = 11 = 4n - 5$, showing that $4n - 4$ is generically sufficient in every dimension $n \ge 2$ rather than universally necessary for all $n$.

## Depends on

- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)

## Proof depends on


- [Phase retrieval problem and quotient metric](phase-retrieval-problem-and-quotient-metric.md)
- [Real complement property and the $2n - 1$ injectivity threshold](real-complement-property-characterization.md)
- [Finite frame](../../hilbert-spaces/frames-in-hilbert-spaces/is-frame.md)
- [Projective incidence variety for complex phase retrieval](phase-retrieval-incidence-variety.md)
- [A nonzero matrix gives a nonzero column polynomial](nonzero-matrix-incidence-polynomial.md)

## Expansion

- **From phase retrieval to the real incidence locus.** Establish the nonzero Hermitian rank-at-most-two kernel criterion and identify the projectivized noninjective frames with the first projection of the real points of $B_{n,m}$, intersected with the locus of spanning families. Project the real points rather than taking the real points of the complex projection. Nonspanning families other than the all-zero family cannot be injective, and their projective classes lie in that projection without being frames: for example four copies of $e_1$ in $\mathbb C^2$, with the rank-one kernel projecting onto $e_2$.
- **Fiber and incidence dimensions.** Identify the image of the second projection, under $(X,Y)\mapsto X+iY$, with the projective rank-at-most-two matrix locus, and establish its dimension $4n-5$. Use the nonzero column polynomial and the dimension facts for affine hypersurfaces, products, and projectivization to show that each fiber over this locus has dimension $m(2n-1)-1$. Apply the dimension theorem for a projection with constant fiber dimension to obtain $\dim B_{n,m}=2nm-m+4n-6$.
- **Generic sufficiency.** Use the dimension bound for the image of the first projection to place it in a proper complex algebraic subset when $m\ge 4n-4$. Obtain a nonzero real polynomial vanishing on the noninjective locus. Show that its nonvanishing defines a nonempty real Zariski-open set of injective frames that is Euclidean open and dense and has full Lebesgue measure.
- **Sharpness for $n=2^k+1$.** Establish the determinantal degree formula and its odd parity in these dimensions. Use complementary projective sections and the conjugate-transpose involution to obtain a Hermitian kernel witness at $m=4n-5$, accounting for multiplicities and nongeneric intersections. Then cover all smaller measurement counts. For the topological comparison, record that the embedding bound rules out $m\le 4n-6$ here, a weaker conclusion than the algebraic one.
- **The eleven-vector exception in dimension four.** Give Vinzant's frame from equation (2) and its injectivity certificate: the elimination and real-root check when $y_{34}\ne 0$, and the exclusion of nonzero solutions on the slice $y_{34}=0$. Apply the Hermitian kernel criterion to conclude injectivity.

## Sources

- A. Conca, D. Edidin, M. Hering, and C. Vinzant, *An algebraic characterization of injectivity in phase retrieval*, Appl. Comput. Harmon. Anal. 38 (2015), 346–356, Theorem 1.1 and Corollary 2.7, [doi:10.1016/j.acha.2014.06.005](https://doi.org/10.1016/j.acha.2014.06.005).
- R. Balan, P. Casazza, and D. Edidin, *On signal reconstruction without phase*, Appl. Comput. Harmon. Anal. 20 (2006), 345–356, Theorem 3.3, [doi:10.1016/j.acha.2005.07.001](https://doi.org/10.1016/j.acha.2005.07.001).
- T. Heinosaari, L. Mazzarella, and M. M. Wolf, *Quantum tomography under prior information*, Comm. Math. Phys. 318 (2013), 355–374, [doi:10.1007/s00220-013-1671-8](https://doi.org/10.1007/s00220-013-1671-8).
- C. Vinzant, *A small frame and a certificate of its injectivity*, in Proc. 2015 Int. Conf. Sampling Theory and Applications (SampTA), 2015, 197–200, [doi:10.1109/SAMPTA.2015.7148879](https://doi.org/10.1109/SAMPTA.2015.7148879).
