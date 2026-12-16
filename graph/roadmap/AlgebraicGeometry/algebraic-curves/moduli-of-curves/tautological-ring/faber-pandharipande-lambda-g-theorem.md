# The Faber–Pandharipande $\lambda_g$-theorem

For every genus $g \ge 1$, marking count $n \ge 1$, and non-negative integers $d_1, \dots, d_n$ with $\sum_{i=1}^n d_i = 2g - 3 + n$, the top Hodge integral $\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \lambda_g$ equals a multinomial coefficient times a universal Bernoulli constant $b_g$.

Explicitly, define the positive rational constant

$$b_g := \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!} \qquad (g \ge 1),$$

so that $b_1 = \frac{1}{24}$, $b_2 = \frac{7}{5760}$, and $b_3 = \frac{31}{967680}$. The Faber–Pandharipande $\lambda_g$-theorem states that for all $g \ge 1$, $n \ge 1$, and $d_1, \dots, d_n \ge 0$ with $d_1 + \dots + d_n = 2g - 3 + n$,

$$\int_{\overline{\mathcal{M}}_{g,n}} \psi_1^{d_1} \cdots \psi_n^{d_n} \lambda_g = \binom{2g - 3 + n}{d_1, \dots, d_n} b_g = \frac{(2g - 3 + n)!}{d_1! \cdots d_n!} \frac{2^{2g-1} - 1}{2^{2g-1}} \frac{|B_{2g}|}{(2g)!}.$$

In particular, setting $n = 1$ and $d_1 = 2g - 2$ gives $\int_{\overline{\mathcal{M}}_{g,1}} \psi_1^{2g-2} \lambda_g = b_g$.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [The string equation for $\psi$-class intersection numbers](string-equation-for-psi-classes.md)
- [The dilaton equation for $\psi$-class intersection numbers](dilaton-equation-for-psi-classes.md)

## Expansion

- Prove that $F(t,k) = 1 + \sum_{g\ge1}\sum_{i=0}^{g} t^{2g}k^i\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2+i}\lambda_{g-i}$ equals $\left(\frac{t/2}{\sin(t/2)}\right)^{k+1}$ (Faber and Pandharipande, 1998, arXiv:math/9810173v1, Theorem 2, p. 3, proved in Section 3.3, p. 18).
- Prove that the case $k = 0$, $1+\sum_{g\ge1}t^{2g}\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2}\lambda_g = \frac{t/2}{\sin(t/2)}$, is equivalent to $\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2}\lambda_g = b_g$ for all $g\ge1$ (stated without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 0.5, (4)–(5), p. 100).
- Prove that $\lambda_g^2 = 0$ on $\overline{\mathcal{M}}_{g,n}$ for $g\ge1$ (used without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.4, Lemma 1, p. 104, citing D. Mumford, *Towards an enumerative geometry of the moduli space of curves*, in *Arithmetic and Geometry*, Part II, Birkhäuser, 1983, 271–328).
- Prove that for $g\ge1$ and $\alpha=(\alpha_1,\dots,\alpha_n)$ with $\alpha_i>0$ for $i>1$ and $d-|\alpha|\ge2$, the integral $I(g,d,\alpha)=\int_{[\overline{\mathcal{M}}_{g,n}(\mathbb{P}^1,d)]^{\mathrm{vir}}}\rho_1^{d-1-|\alpha|}\prod_{i=1}^n\rho_i\psi_i^{\alpha_i}c_{\mathrm{top}}(R)\lambda_g$ vanishes, where $R=R^1\pi_*\mu^*\mathcal{O}_{\mathbb{P}^1}(-1)$ and $\rho_i=\mathrm{ev}_i^*c_1(\mathcal{O}_{\mathbb{P}^1}(1))$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.3, (8), p. 103).
- Prove that, for the $\mathbb{C}^*$-linearizations of Section 1.2, the virtual localization formula expresses $I(g,d,\alpha)$ as a sum over comb graphs whose vertices over $p_1$ all have genus $0$ and carry at most one marking, with no marking on the vertex over $p_2$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.4, Proposition 1, pp. 104–105, applying the localization formula of T. Graber and R. Pandharipande, *Localization of virtual classes*, Invent. Math. 135 (1999), 487–518).
- Prove that the vanishing of $I(g,d,\alpha)$ yields linear relations, independent of $g\ge1$, among the integrals $\langle d_1,\dots,d_k\rangle_g=\int_{\overline{\mathcal{M}}_{g,k}}\lambda_g\big/\prod_{j=1}^k(1-d_j\psi_j)$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.6, (13), p. 106).
- Prove that the integrals of $\psi$-class monomials against $\lambda_g$ satisfy the [string equation](string-equation-for-psi-classes.md) and the [dilaton equation](dilaton-equation-for-psi-classes.md) (used without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.1, p. 108, citing E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry, Lehigh Univ., 1991, 243–310).
- Prove that for $g = 1$ the $\lambda_1$ formula follows from the string equation, since every $\lambda_1$ integral contains a factor $\psi_i^0$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.1, p. 108).
- Prove that the partition matrices $A$ and $A^S$ indexed by ordered and unordered partitions of $r$ into $s$ parts are invertible (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.2, Lemmas 2–3, pp. 109–110, proved in Section 3.1, p. 116).
- Prove that for $g\ge2$ the integrals $\langle d_1,\dots,d_k\rangle_g$ with $\sum_j d_j = 2g-3$ determine the primitive $\lambda_g$ integrals, those with no factor $\psi_i^0$ or $\psi_i^1$, so that the $\lambda_g$ formula is equivalent to $\langle d_1,\dots,d_k\rangle_g = d^{k-1}\langle d\rangle_g$ for $\sum_j d_j = d$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.3, Proposition 3 and (18), pp. 110–111).
- Prove that the values $\langle d_1,\dots,d_k\rangle_g = d^{k-1}\langle d\rangle_g$ solve the relations (13), by the genus-$0$ localization relations (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.4, (22), pp. 111–112).
- Prove that the matrices $B$ and $B^S$ of Section 2.5 have rank equal to the number of unordered partitions of $r$ into $s$ parts (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.5, Lemmas 4–5, pp. 113–114, proved in Section 3.2, p. 118).
- Prove that for every $d\ge1$ the relations (13) admit at most a one-dimensional space of solutions for the degree-$d$ integrals $\langle d_1,\dots,d_k\rangle_g$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.6, Proposition 4, pp. 114–116).

## Sources

- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), Theorem 2, pp. 173–199, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- C. Faber and R. Pandharipande, *Hodge integrals, partition matrices, and the $\lambda_g$ conjecture*, Ann. of Math. (2) 157 (2003), Theorem 1, pp. 97–124, [https://doi.org/10.4007/annals.2003.157.97](https://doi.org/10.4007/annals.2003.157.97).
- arXiv:math/9810173v1 (1998), read; published as Invent. Math. 139 (2000), 173–199.
- arXiv:math/9908052v3 (2004), read; published as Ann. of Math. (2) 157 (2003), 97–124.
