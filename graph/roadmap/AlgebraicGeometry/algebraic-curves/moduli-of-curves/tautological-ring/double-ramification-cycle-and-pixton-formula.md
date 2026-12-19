# Double ramification cycles and the Janda–Pandharipande–Pixton–Zvonkine formula

For any vector $A = (a_1, \dots, a_n) \in \mathbb{Z}^n$ with $\sum_{i=1}^n a_i = 0$ and $2g - 2 + n > 0$, the double ramification cycle $\mathrm{DR}_g(A) \in H^{2g}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q})$ is tautological and equals the constant term in $r$ of Pixton's polynomial weighting sum over stable graphs.

For $A \ne 0$, the restriction of $\mathrm{DR}_g(A)$ to the open locus $\mathcal{M}_{g,n}$ is the codimension-$g$ cycle of marked curves $(C; p_1, \dots, p_n)$ satisfying $\mathcal{O}_C(\sum_{i=1}^n a_i p_i) \cong \mathcal{O}_C$ (whereas for $A = 0$ the condition holds on all of $\mathcal{M}_{g,n}$ and $\mathrm{DR}_g(0, \dots, 0) = (-1)^g \lambda_g$ via the obstruction bundle $\mathbb{E}^\vee$). Globally on $\overline{\mathcal{M}}_{g,n}$ for every $A$ with $\sum a_i = 0$, $\mathrm{DR}_g(A)$ is defined as the pushforward of the virtual fundamental class of the moduli space of rubber maps to $\mathbb{P}^1$ relative to $0$ and $\infty$ with ramification profile $A$. For each integer $r \ge 1$, let $P_g^{g, r}(A) \in R^g(\overline{\mathcal{M}}_{g,n})$ be Pixton's codimension-$g$ class summed over $\Gamma \in G_{g,n}$ and mod-$r$ weightings $w$ balancing $A$ at every vertex. The Janda–Pandharipande–Pixton–Zvonkine theorem proves:

1. for $r$ sufficiently large, $P_g^{g, r}(A)$ is a polynomial in $r$ with coefficients in $R^g(\overline{\mathcal{M}}_{g,n})$;
2. its constant term at $r = 0$ equals the double ramification cycle:

$$\mathrm{DR}_g(A) = 2^{-g} P_g^{g, 0}(A) \in R^g(\overline{\mathcal{M}}_{g,n}) \subseteq H^{2g}(\overline{\mathcal{M}}_{g,n}, \mathbb{Q}).$$

In particular, $\mathrm{DR}_g(0, \dots, 0) = (-1)^g \lambda_g$, and $\mathrm{DR}_g(A)$ is a polynomial of degree $2g$ in $(a_1, \dots, a_n)$.

## Depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Weighted Graph Class](../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)
- [Polynomiality of Pixton's weighting sums](../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)

## Proof depends on

- [Additive generation of $R^*(\overline{\mathcal{M}}_{g,n})$ by decorated boundary strata](decorated-strata-additive-generators.md)
- [Hodge $\lambda$-classes on $\overline{\mathcal{M}}_{g,n}$](lambda-classes-on-mbar-gn.md)
- [Weighted Graph Class](../../../enumerative-geometry/relative-maps-and-degenerations/pixton-chow-operators/weighted-graph-class.md)
- [Polynomiality of Pixton's weighting sums](../../../enumerative-geometry/relative-maps-and-degenerations/pixton-polynomiality.md)

## Expansion

- Prove that for $k = 0$ the moduli space $\overline{\mathcal{M}}^{r}_{g;a_1,\dots,a_n}$ of $r$th roots has a compactification carrying a universal curve $\pi$ and a universal line bundle $\mathcal{L}$ with $\mathcal{L}^{\otimes r} \cong \mathcal{O}(-\sum_{i=1}^n a_i x_i)$, together with a map $\epsilon$ to $\overline{\mathcal{M}}_{g,n}$ (used without proof in Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 1.2, (11), p. 21, citing A. Chiodo, *Stable twisted curves and their r-spin structures*, Ann. Inst. Fourier 58 (2008), 1635–1689, and T. J. Jarvis, *Geometry of the moduli of higher spin curves*, Int. J. Math. 11 (2000), 637–663).
- Prove Chiodo's formula for the Chern characters of $R^\bullet\pi_*\mathcal{L}$: $\mathrm{ch}_m = \frac{B_{m+1}(k/r)}{(m+1)!}\kappa_m - \sum_{i=1}^n \frac{B_{m+1}(a_i/r)}{(m+1)!}\psi_i^m + \frac{r}{2}\sum_{w=0}^{r-1} \frac{B_{m+1}(w/r)}{(m+1)!}\,\xi_{w*}\frac{(\psi')^m-(-\psi'')^m}{\psi'+\psi''}$ (used without proof in Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 1.3, proof of Proposition 4, (16), p. 25, citing A. Chiodo, *Towards an enumerative geometry of the moduli space of twisted curves and rth roots*, Compos. Math. 144 (2008), 1461–1496).
- Prove that the total Chern class $c(-R^\bullet\pi_*\mathcal{L})$ is the sum over stable graphs $\Gamma$ and $k$-weightings $w$ mod $r$ of $\frac{r^{|E(\Gamma)|}}{|\mathrm{Aut}(\Gamma)|}\xi_{\Gamma,w*}$ of the product of the vertex, leg and edge factors built from $B_{m+1}(k/r)\kappa_m(v)$, $B_{m+1}(a_i/r)\psi_{h_i}^m$ and $B_{m+1}(w(h)/r)$ (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Proposition 4 and its proof, pp. 24–25).
- Prove that $\epsilon_* c(-R^\bullet\pi_*\mathcal{L}) \in R^*(\overline{\mathcal{M}}_{g,n})$ is given by the same sum with $r^{|E(\Gamma)|}$ replaced by $r^{2g-1-h^1(\Gamma)}$ and $\xi_{\Gamma,w*}$ by $\xi_{\Gamma*}$ (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Corollary 4 and its proof, pp. 25–26).
- Prove that for a fixed stable graph $\Gamma$ and a polynomial $Q$ in variables indexed by the half-edges of $\Gamma$, the sum $F(r) = \sum_{w} Q(w(h_1),\dots,w(h_{|H(\Gamma)|}))$ over all $k$-weightings mod $r$ of $\Gamma$ is, for all sufficiently large $r$, a polynomial in $r$ divisible by $r^{h^1(\Gamma)}$ (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Proposition 3′′, p. 26, and Appendix, Sections A.2–A.3, pp. 46–53).
- Prove that for every degree $d \ge 0$ the classes $r^{2d-2g+1}\epsilon_* c_d(-R^\bullet\pi_*\mathcal{L})$ and $2^{-d}P^{d,r,k}_g(A)$ in $R^d(\overline{\mathcal{M}}_{g,n})$ are polynomials in $r$ for $r$ sufficiently large, with the same constant term (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Proposition 5, pp. 27–29).
- Prove that for $r > |\mu| = |\nu|$, where $\mu$ and $\nu$ are the partitions given by the positive and negative parts of $A$, the moduli space $\overline{\mathcal{M}}_{g,I,\mu}(\mathbb{P}^1[r],\nu)$ of stable maps to $\mathbb{P}^1$ with an orbifold point $B\mathbb{Z}_r$ at $0$ and relative to $\infty$ has a perfect obstruction theory with virtual dimension $2g-2+n$ (used without proof in Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 2.2, (18), p. 30, citing P. Johnson, R. Pandharipande and H.-H. Tseng, *Abelian Hurwitz–Hodge integrals*, Michigan Math. J. 60 (2011), 171–198, Section 1.1).
- Prove that for $r > |\mu|$ the $\mathbb{C}^*$-fixed loci of $\overline{\mathcal{M}}_{g,I,\mu}(\mathbb{P}^1[r],\nu)$ are indexed by decorated bipartite graphs $\Phi$ with no unstable genus-$0$ vertices over $0$ carrying no marking (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 2.3, pp. 31–33, Lemma 6).
- Prove the virtual localization formula expressing $[\overline{\mathcal{M}}_{g,I,\mu}(\mathbb{P}^1[r],\nu)]^{\mathrm{vir}}$ as the sum over $\Phi$ of $\frac{1}{|\mathrm{Aut}(\Phi)|\prod_e d_e}\iota_*\frac{[\overline{\mathcal{M}}_\Phi]^{\mathrm{vir}}}{e(\mathrm{Norm}^{\mathrm{vir}})}$, with one factor $\prod_{e\in E(v)}\frac{r}{t/d_e-\psi_e}\cdot\sum_{d\ge0} c_d(-R^\bullet\pi_*\mathcal{L})\,(t/r)^{g(v)-1+|E(v)|-d}$ for each stable vertex $v$ over $0$ and one factor $-\frac{\prod_{e} d_e}{t+\psi_\infty}$ when the target degenerates (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 2.4, (19)–(22), pp. 34–36, applying the localization formula of T. Graber and R. Pandharipande, *Localization of virtual classes*, Invent. Math. 135 (1999), 487–518).
- Prove that the coefficient of $t^{-1}$ in $\epsilon_*[\overline{\mathcal{M}}_{g,I,\mu}(\mathbb{P}^1[r],\nu)]^{\mathrm{vir}}$ vanishes, because this push-forward lies in $A^*(\overline{\mathcal{M}}_{g,n}) \otimes \mathbb{Q}[t]$ (stated without proof in Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 2.5.1, p. 37).
- Prove that, with $s=tr$ and $\widehat{c}_d=r^{2d-2g+1}\epsilon_*c_d(-R^\bullet\pi_*\mathcal{L})$, after push-forward by $\epsilon$, multiplication by $t$ and extraction of the coefficient of $r^0$, only the graph $\Phi'$ with one stable vertex of genus $g$ over $0$ and the graph $\Phi''$ with one stable vertex of genus $g$ over $\infty$ contribute and the result is $\mathrm{Coeff}_{r^0}\sum_{d\ge0}\widehat{c}_d\,s^{g-d}-\mathrm{DR}_g(A)$ (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Section 2.5.3, (27), p. 39).
- Prove that for $k=0$, $\mathrm{DR}_g(A)=\mathrm{Coeff}_{r^0}\, r\,\epsilon_*c_g(-R^\bullet\pi_*\mathcal{L})$ (Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Sections 2.5.3–2.5.4, (28)–(29), p. 40).
- Prove that $P^{d,k}_g(a_1,\dots,a_n)$ is, for fixed $g$, $d$, $k$ and $n$, polynomial in $a_1,\dots,a_n$ on $\{(a_1,\dots,a_n)\in\mathbb{Z}^n : \sum_i a_i = k(2g-2+n)\}$ (used without proof in Janda, Pandharipande, Pixton and Zvonkine, 2016, arXiv:1602.04705v2, Appendix, Section A.4, p. 53, citing A. Pixton, *On combinatorial properties of the explicit expression for double ramification cycles*, in preparation).

This frontier theorem is still to be expanded into modular steps:

- definition of the moduli space of rubber stable maps to $\mathbb{P}^1$ relative to $0, \infty$ and its virtual fundamental class defining $\mathrm{DR}_g(A)$ (Janda–Pandharipande–Pixton–Zvonkine 2017, §0.2);
- polynomiality of Pixton's mod-$r$ graph weighting sums $P_g^{d,r}(A)$ via Ehrhart-type lattice counting (recorded in the polynomiality node for $S(r)$);

## Sources

- F. Janda, R. Pandharipande, A. Pixton, and D. Zvonkine, *Double ramification cycles on the moduli spaces of curves*, Publ. Math. IHÉS 125 (2017), Theorem 1, pp. 221–266, [https://doi.org/10.1007/s10240-017-0088-x](https://doi.org/10.1007/s10240-017-0088-x).
- R. Hain, *Normal functions and the geometry of moduli spaces of curves*, in *Handbook of Moduli, Vol. I*, ALM 24, International Press, 2013, §11, pp. 527–578.
- arXiv:1602.04705v2 (2016), read; published as Publ. Math. IHÉS 125 (2017), 221–266.
