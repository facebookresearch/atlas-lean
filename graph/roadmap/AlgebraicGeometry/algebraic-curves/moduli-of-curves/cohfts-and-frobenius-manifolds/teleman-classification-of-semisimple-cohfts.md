# Teleman's classification theorem for semisimple cohomological field theories

Teleman's classification theorem proves that every semisimple CohFT $\Omega$ with flat unit is uniquely reconstructed from its degree-$0$ topological part $\omega$ by the action of a unique symplectic Givental $R$-matrix $R(z) \in G_+$, which for a homogeneous CohFT is completely determined by the genus-$0$ Frobenius manifold.

**Theorem (Teleman 2012).** Let $\Omega = \{\Omega_{g,n} \colon V^{\otimes n} \to H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{C})\}$ be a CohFT with flat unit $\mathbf{1}$ whose degree-$0$ Frobenius algebra $\omega = (V, \eta, \bullet, \mathbf{1})$ is **semisimple**. Then:

1. **Existence and uniqueness of $R$-matrix**: there exists a unique symplectic element $R(z) = \operatorname{Id}_V + \sum_{k \ge 1} R_k z^k \in G_+$ such that, with the flat-unit translation $T_R(z) = z(\mathbf{1} - R^{-1}(z)\mathbf{1})$,

$$\Omega = R \cdot (T_R \cdot \omega)$$

in $H^*(\overline{\mathcal{M}}_{g,n}, \mathbb{C})$ for every $g, n \ge 0$ with $2g - 2 + n > 0$;
2. **Tautological membership**: in particular, every class $\Omega_{g,n}(v_1, \dots, v_n)$ of a semisimple CohFT with flat unit lies in the cohomological tautological ring $RH^*(\overline{\mathcal{M}}_{g,n})$;
3. **Homogeneous reconstruction (Givental's formula)**: if $\Omega$ is homogeneous with Euler vector field $E$ of conformal dimension $d$, then under the reciprocal loop-parameter identification $z_{\mathrm{Giv}} = z_{\mathrm{Dub}}^{-1}$ (converting Dubrovin's irregular singularity at $z_{\mathrm{Dub}} = \infty$ to Givental's expansion point $z_{\mathrm{Giv}} = 0$), $R(z)$ is the unique normalized formal asymptotic solution of Dubrovin's deformed flat connection $\widetilde{\nabla}_{\partial_z}$, equivalently determined recursively in normalized canonical frames by $[R_{m+1}, U] = (m + V) R_m$ where $U = \operatorname{diag}(u_1, \dots, u_N)$ and $V = \Psi \mu \Psi^{-1}$, so the entire higher-genus CohFT is uniquely determined by the genus-$0$ Frobenius manifold alone.

## Depends on

- [Classification of 2D topological field theories and semisimple degree-$0$ CohFTs](topological-field-theory-and-semisimple-classification.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)

## Proof depends on

- [Classification of 2D topological field theories and semisimple degree-$0$ CohFTs](topological-field-theory-and-semisimple-classification.md)
- [Givental's $R$-matrix and translation actions on cohomological field theories](givental-r-matrix-and-translation-action-on-cohfts.md)
- [Semisimple Frobenius manifolds, canonical coordinates, and Darboux–Egoroff equations](semisimple-frobenius-manifolds-and-canonical-coordinates.md)
- [Madsen–Weiss theorem on the stable cohomology of $\mathcal{M}_g$](../tautological-ring/madsen-weiss-stable-cohomology-of-moduli-of-curves.md)

## Expansion

- Prove that for the classifying spaces $M^n_{g,m}$ of genus-$g$ surfaces with $m+n$ ordered points and unit tangent vectors at the first $m$, the maps $M^n_{g,m}\to M^n_{g,m-1}$ and $M^n_{g,m}\to M^n_{g+1,m}$ given by sewing in a disk and by sewing on a two-holed torus induce isomorphisms in homology in degrees less than $(g-1)/2$ (used without proof in Teleman, 2012, arXiv:0712.0160v3, Section 2.16, Theorem 2.17, p. 15, citing J. L. Harer, *Stability of the homology of the mapping class groups of orientable surfaces*, Ann. of Math. (2) 121 (1985), 215–249, and N. V. Ivanov, *Stabilization of the homology of Teichmüller modular groups*, Leningrad Math. J. 1 (1990), 675–691).
- Prove that in total degree less than $(g-1)/2$, $H^\bullet(M^n_g;\mathbb{Q})\cong H^\bullet(M_g;\mathbb{Q})[\psi_1,\dots,\psi_n]$ (Teleman, 2012, arXiv:0712.0160v3, Section 2.16, Corollary 2.18, pp. 15–16).
- Prove the [Madsen–Weiss theorem](../tautological-ring/madsen-weiss-stable-cohomology-of-moduli-of-curves.md) in the form that, in the stable range, $H^\bullet(M_g;\mathbb{Q})=\mathbb{Q}[\kappa_1,\kappa_2,\dots]$ (used without proof in Teleman, 2012, arXiv:0712.0160v3, Section 2.16, Theorem 2.19, p. 16, citing I. Madsen and M. Weiss, *The stable mapping class group and stable homotopy theory*, in *European Congress of Mathematics*, Eur. Math. Soc., Zürich, 2005, 283–307).
- Prove that every primitive rational cohomology class on the stable classifying space $M_{\infty,1}$ is a linear combination of the $\kappa$-classes (Teleman, 2012, arXiv:0712.0160v3, Section 2.20, Corollary 2.22, p. 16).
- Prove that in a fixed-boundary family field theory on a semisimple Frobenius algebra $A$ with normalised canonical basis $(p_i)$, the operator ${}^m\tilde Z^n_g$ (with $m$ and $n$ not both $0$) has nonzero entries only between $p_i^{\otimes n}$ and $p_i^{\otimes m}$, and these entries are $\theta_i^{\chi/2}\exp\{\sum_{j>0}a_{ij}\kappa_j\}$ for fixed complex numbers $a_{ij}$ (Teleman, 2012, arXiv:0712.0160v3, Section 3, Proposition 3.3, p. 17).
- Prove that for $(g,m,n)\ne(1,0,0)$ the class ${}^nZ^m_g$ of a semisimple free-boundary family field theory transforms each input by $E^{-1}(\psi)$, multiplies the product by $\alpha^g\cdot\tilde Z^+(\kappa)$, comultiplies the result out to $A^{\otimes n}$, and transforms each output by $E(-\psi)$ (Teleman, 2012, arXiv:0712.0160v3, Section 3, Proposition 3.11, pp. 18–19).
- Prove that the vacuum of the semisimple free-boundary theory built from the data $E$ and $\tilde Z$ is $v(z)=E(z)\bigl(\exp\{-\sum_{j>0}a_jz^j\}\bigr)$ (Teleman, 2012, arXiv:0712.0160v3, Section 3.12, Proposition 3.14, p. 19).
- Prove that in a semisimple cohomological field theory the datum $E$ satisfies $E^*(z)=E^{-1}(-z)$ (Teleman, 2012, arXiv:0712.0160v3, Section 4.6, pp. 21–22).
- Prove that for every Frobenius algebra $A$ and data $\tilde Z^+$, $E$ and $B$ with $B'(z,-z)=E^{-1}(-z)^*E^{-1}(z)$ there is a Lefschetz theory with nodal bilinear form $B$ that is given on smooth surface families by the free-boundary formula (Teleman, 2012, arXiv:0712.0160v3, Section 4, Proposition 4.10, p. 22).
- Prove that for a tubular neighbourhood $N$ of $\overline{M}^n_g\times{}^1M^1_G$ in $\overline{M}^n_{g+G}$, the projection $\partial N\to\overline{M}^n_g\times M^1_G$ forgetting the point $+$ induces $H^\bullet(\partial N)\cong H^\bullet(\overline{M}^n_g)\otimes H^\bullet(M_G)[\psi_-]$ in degrees less than $(G-1)/2$ (Teleman, 2012, arXiv:0712.0160v3, Section 5.5, Lemma 5.6, p. 25).
- Prove that for $n>0$ the class $Z^n_g$ of a semisimple Deligne–Mumford theory on $\overline{M}^n_g$ is uniquely determined by its classes on smooth surfaces and its nodal factorisation rule (Teleman, 2012, arXiv:0712.0160v3, Section 5.5, p. 25).
- Prove that every transform of a Deligne–Mumford theory under $Sp^+\ltimes H^+$ is again a Deligne–Mumford theory (Teleman, 2012, arXiv:0712.0160v3, Section 6.6, Proposition 6.9, p. 30).
- Prove that the trivial theory $I_A$ transforms under $g\cdot e^V\cdot\zeta\in GL^+\ltimes(\exp(\Delta)\times H^+)$ into the semisimple theory based on the algebra $A'$ with parameters $\tilde Z=\exp'\{\sum_{j\ge0}a'_j\kappa_j\}$, $E(z)=g(z)$ and $W(z_1,z_2)=V(z_1,z_2)$, where $\sum_{j\ge0}a'_jz^j$ is the Taylor expansion of $\log'\alpha^{1/2}-\log'(1+\zeta/z)$ (Teleman, 2012, arXiv:0712.0160v3, Section 6.12, Proposition 6.13, pp. 31–32).
- Prove that the pointwise embedding $E\mapsto\hat E$ of $Sp^+_L$ into $Sp$ agrees with the embedding $E\mapsto E\cdot e^{W_E}$, where $W_E(z_1,z_2)=\frac{E(z_1)^{-1}E(-z_2)-\mathrm{Id}}{z_1+z_2}$ (Teleman, 2012, arXiv:0712.0160v3, Section 6.15, Proposition 6.17, pp. 32–33).
- Prove that in the theory obtained from $I_A$ by the group element $\hat E\cdot\zeta$, the vacuum $v$ satisfies $\zeta=z\bigl(E^{-1}(z)(v)-1\bigr)$ (Teleman, 2012, arXiv:0712.0160v3, Section 6.18, p. 33).
- Prove that every class $\Omega_{g,n}(v_1,\dots,v_n)$ of a semisimple cohomological field theory with flat unit lies in $RH^*(\overline{\mathcal{M}}_{g,n})$ (not covered in Teleman, 2012, arXiv:0712.0160v3).
- Prove that if a Deligne–Mumford theory $Z$ is a cohomological field theory, then so is each of its deformations ${}_uZ$, $u\in U$ (stated without proof in Teleman, 2012, arXiv:0712.0160v3, Section 7, Proposition 7.2, p. 33).
- Prove that in a homogeneous semisimple cohomological field theory, $E_u(z)$, $\tilde Z^+_u$ and $v_u(z)$ are invariant under the shifted Lie action $L^+$ of the Euler field $\xi$ (Teleman, 2012, arXiv:0712.0160v3, Section 7.15, Proposition 7.19, pp. 38–39).
- Prove that under the change of notation $\Psi=\Pi$, $R(z)=\Pi^{-1}E(z)\Pi$, the system of Proposition 8.2(ii) is Givental's system (stated without proof in Teleman, 2012, arXiv:0712.0160v3, Section 8.1, p. 39).
- Prove that the system $\partial F/\partial v=-\frac{(v\cdot_u)}{z}\circ F$ for $F(z)=E_u(z)\circ\Pi_u\circ\exp(-u^*/z)$ has solutions with $R(z)=\Pi^{-1}E(z)\Pi\equiv\mathrm{Id}\pmod z$ and $R_u(z)R^*_u(-z)=\mathrm{Id}$, unique up to right multiplication by $\exp(H_1z+H_3z^3+\dots)$ with constant diagonal matrices $H_{2i+1}$ (used without proof in Teleman, 2012, arXiv:0712.0160v3, Section 8.1, Proposition 8.4, p. 39, citing B. Dubrovin, *Geometry of 2D topological field theories*, in *Integrable Systems and Quantum Groups*, Lecture Notes in Math. 1620, Springer, 1996, 120–348, and A. Givental, *Semisimple Frobenius structures at higher genus*, Int. Math. Res. Not. 2001, no. 23, 1265–1286).
- Prove that in the homogeneous case exactly one of these solutions $R$ is invariant under the Euler field (used without proof in Teleman, 2012, arXiv:0712.0160v3, Section 8.1, Proposition 8.4, p. 39, citing B. Dubrovin, *Geometry of 2D topological field theories*, in *Integrable Systems and Quantum Groups*, Lecture Notes in Math. 1620, Springer, 1996, 120–348, and A. Givental, *Semisimple Frobenius structures at higher genus*, Int. Math. Res. Not. 2001, no. 23, 1265–1286).
- Prove that the cohomological field theory with flat vacuum defined by $E$ is homogeneous of weight $d$ for $\xi$ if and only if $\mu(\mathbf 1)=-\frac d2\mathbf 1$ and $[(\xi_0\cdot),E_{k+1}]+(\mu+k)E_k=0$ for all $k\ge0$ (Teleman, 2012, arXiv:0712.0160v3, Section 8.11, Proposition 8.12, p. 41).
- Prove that at a semisimple point where $(\xi\cdot)$ has distinct eigenvalues, in the normalised canonical basis the second equation of Proposition 8.12 determines the off-diagonal entries of $E_k$ from $E_{k-1}$ (Teleman, 2012, arXiv:0712.0160v3, Section 8.14, proof of Theorem 8.15, p. 42).
- Prove that at such a point the diagonal entries of $E_k$ are determined by its off-diagonal entries through the vanishing of the diagonal entries of $[(\xi\cdot),E_{k+1}]$ and of $\mu$ (Teleman, 2012, arXiv:0712.0160v3, Section 8.14, proof of Theorem 8.15, p. 42).
- Prove that under the identification $z_{\mathrm{Giv}}=z_{\mathrm{Dub}}^{-1}$, the $R$-matrix of a homogeneous semisimple cohomological field theory is the unique normalized formal asymptotic solution of Dubrovin's deformed flat connection $\widetilde\nabla_{\partial_z}$ (not covered in Teleman, 2012, arXiv:0712.0160v3).

## Sources

- C. Teleman, *The structure of 2D semi-simple field theories*, Invent. Math. 188 (2012), Theorem 1 and Theorem 2, pp. 525–588, [https://doi.org/10.1007/s00222-011-0352-5](https://doi.org/10.1007/s00222-011-0352-5).
- A. B. Givental, *Gromov–Witten invariants and quantization of quadratic Hamiltonians*, Mosc. Math. J. 1 (2001), Main Theorem, pp. 551–568, [https://doi.org/10.17323/1609-4514-2001-1-4-551-568](https://doi.org/10.17323/1609-4514-2001-1-4-551-568).
- R. Pandharipande, A. Pixton, and D. Zvonkine, *Relations on $\overline{\mathcal{M}}_{g,n}$ via $3$-spin structures*, J. Amer. Math. Soc. 28 (2015), §2.3, Theorem 2.1, pp. 296–299, [https://doi.org/10.1090/S0894-0347-2014-00808-0](https://doi.org/10.1090/S0894-0347-2014-00808-0).
- arXiv:0712.0160v3 (2012), read; published as Invent. Math. 188 (2012), 525–588.
