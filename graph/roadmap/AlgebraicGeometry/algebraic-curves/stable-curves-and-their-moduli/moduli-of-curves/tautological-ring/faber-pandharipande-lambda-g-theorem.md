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
- [Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$ and tautological membership of $\lambda_k$](mumford-relation-for-lambda-classes.md)

## Expansion

- Prove that $F(t,k) = 1 + \sum_{g\ge1}\sum_{i=0}^{g} t^{2g}k^i\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2+i}\lambda_{g-i}$ equals $\left(\frac{t/2}{\sin(t/2)}\right)^{k+1}$ (Faber and Pandharipande, 1998, arXiv:math/9810173v1, Theorem 2, p. 3, proved in Section 3.3, p. 18).
- Prove that the case $k = 0$, $1+\sum_{g\ge1}t^{2g}\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2}\lambda_g = \frac{t/2}{\sin(t/2)}$, is equivalent to $\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2}\lambda_g = b_g$ for all $g\ge1$ (Faber and Pandharipande, 1998, arXiv:math/9810173v1, Section 4.2, Lemma 1, pp. 19–20).
- Prove that $\lambda_g^2 = 0$ on $\overline{\mathcal{M}}_{g,n}$ for $g\ge1$ ([Mumford's relation $c(\mathbb{E}) c(\mathbb{E}^\vee) = 1$ and tautological membership of $\lambda_k$](mumford-relation-for-lambda-classes.md)).
- Prove that the virtual localization formula expresses the integrals over $[\overline{\mathcal{M}}_{g,n}(\mathbb{P}^1,d)]^{\mathrm{vir}}$ in the next step, with the linearizations given in the step on comb graphs, as a sum over the decorated graphs indexing the $\mathbb{C}^*$-fixed loci of products of Hodge integrals, one over the moduli space of stable curves of each stable vertex, weighted by the usual factors of the edges and of the unstable vertices. For another insertion the formula still integrates the restricted insertion, divided by the equivariant Euler class of the virtual normal bundle, over the fixed loci, but the restriction need not be a polynomial in cotangent line and Hodge classes, so the result need not be made of Hodge integrals (used without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.4, pp. 103–104, citing T. Graber and R. Pandharipande, *Localization of virtual classes*, Invent. Math. 135 (1999), 487–518).
- Prove that for integers $g\ge1$, $d\ge2$ and $n\ge1$ and every $n$-tuple $\alpha=(\alpha_1,\dots,\alpha_n)$ of nonnegative integers with sum $|\alpha|\le d-2$ and $\alpha_i>0$ for $i>1$, the integral over $[\overline{\mathcal{M}}_{g,n}(\mathbb{P}^1,d)]^{\mathrm{vir}}$ of $\rho_1^{d-1-|\alpha|}\prod_{i=1}^n\rho_i\psi_i^{\alpha_i}\,c_{\mathrm{top}}(R)\,\lambda_g$ vanishes, where $R=R^1\pi_*\mu^*\mathcal{O}_{\mathbb{P}^1}(-1)$ for the projection $\pi$ and the map $\mu$ to $\mathbb{P}^1$ of the universal curve, and $\rho_i=\mathrm{ev}_i^*c_1(\mathcal{O}_{\mathbb{P}^1}(1))$ for the evaluation $\mathrm{ev}_i$ at the $i$-th marking (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.3, (8), p. 103).
- Let $p_1,p_2$ be the fixed points of a $\mathbb{C}^*$-action on $\mathbb{P}^1$ that is linearized with weights $[1,0]$ on $\mathcal{O}(1)$ and $[0,1]$ on $\mathcal{O}(-1)$, the first weight at $p_1$ and the second at $p_2$. A comb graph has one vertex over $p_2$, and each of its vertices over $p_1$ is joined to that vertex by exactly one edge. Prove that only comb graphs whose vertices over $p_1$ all have genus $0$ and carry at most one marking, with no marking on the vertex over $p_2$, contribute to these integrals (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.4, Proposition 1, pp. 103–105).
- For positive integers $d_1,\dots,d_k$ put $\langle d_1,\dots,d_k\rangle_g=\int_{\overline{\mathcal{M}}_{g,k}}\lambda_g\big/\prod_{j=1}^k(1-d_j\psi_j)$, which does not depend on the order of the $d_j$. Prove that the vanishing of these integrals yields, for every $d\ge2$ and every $\alpha$ as above, the linear relation

    $$\sum_{\Gamma}\frac1{|\mathrm{Aut}(\Gamma)|}\prod_{j=1}^{n}d_j^{-\alpha_j}\prod_{j=n+1}^{k}(-d_j)^{-1}\prod_{j=1}^{k}\frac{d_j^{\,d_j}}{d_j!}\,\langle d_1,\dots,d_k\rangle_g=0 .$$

    Here $\Gamma$ runs over the ways to write $d=d_1+\dots+d_k$ with $k\ge n$ and positive integers $d_j$, where the first $n$ parts are ordered, one for each marking, and the remaining parts $\{d_{n+1},\dots,d_k\}$ are taken up to order; $\mathrm{Aut}(\Gamma)$ is the group that permutes equal parts among these remaining ones. The coefficients do not depend on $g\ge1$. The localization relations are all of these equations together, for every $d\ge2$ and every such $\alpha$ (stated without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 1.6, (12) and (13), p. 106).
- Prove that for $g\ge1$, $k\ge1$ and $\alpha_1,\dots,\alpha_k\ge0$, $\int_{\overline{\mathcal{M}}_{g,k+1}}\psi_1^{\alpha_1}\cdots\psi_k^{\alpha_k}\psi_{k+1}^0\lambda_g=\sum_{i:\,\alpha_i>0}\int_{\overline{\mathcal{M}}_{g,k}}\psi_1^{\alpha_1}\cdots\psi_i^{\alpha_i-1}\cdots\psi_k^{\alpha_k}\lambda_g$ ([The string equation for $\psi$-class intersection numbers](string-equation-for-psi-classes.md)).
- Prove that for $g\ge1$, $k\ge1$ and $\alpha_1,\dots,\alpha_k\ge0$, $\int_{\overline{\mathcal{M}}_{g,k+1}}\psi_1^{\alpha_1}\cdots\psi_k^{\alpha_k}\psi_{k+1}\lambda_g=(2g-2+k)\int_{\overline{\mathcal{M}}_{g,k}}\psi_1^{\alpha_1}\cdots\psi_k^{\alpha_k}\lambda_g$ ([The dilaton equation for $\psi$-class intersection numbers](dilaton-equation-for-psi-classes.md)).
- Prove that for $n\ge1$ and $d_1+\dots+d_n=n-1$ some $d_i$ is $0$, so every top-degree integral $\int_{\overline{\mathcal{M}}_{1,n}}\psi_1^{d_1}\cdots\psi_n^{d_n}\lambda_1$ contains a factor $\psi_i^0$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.1, p. 108).
- Prove that for $g = 1$ the identities $\int_{\overline{\mathcal{M}}_{1,n}}\psi_1^{d_1}\cdots\psi_n^{d_n}\lambda_1=\binom{n-1}{d_1,\dots,d_n}\int_{\overline{\mathcal{M}}_{1,1}}\lambda_1$ for all $n\ge1$ and $d_1+\dots+d_n=n-1$ follow from the string equation (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.1, p. 108).
- Prove that for integers $r\ge s>0$ the square matrix $A$, with rows and columns indexed by the ordered partitions $X=(x_1,\dots,x_s)$, $Y=(y_1,\dots,y_s)$ of $r$ into $s$ positive parts and entries $A(X,Y)=\prod_{j=1}^s x_j^{\,y_j-1}$, is invertible (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.2, Lemma 2, p. 109, proved in Section 3.1, pp. 116–117).
- Prove that for integers $r\ge s>0$ the square matrix $A^S$, with rows and columns indexed by the unordered partitions $P=\{p_1,\dots,p_s\}$, $Q=\{q_1,\dots,q_s\}$ of $r$ into $s$ parts and entries $A^S(P,Q)=s!\sum_{\sigma\in S_s}\prod_{j=1}^s p_j^{\,q_{\sigma(j)}-1}$, is invertible (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.2, Lemma 3, pp. 109–110).
- Prove that for $g\ge2$ the values of the primitive $\lambda_g$ integrals $\int_{\overline{\mathcal{M}}_{g,l}}\psi_1^{1+e_1}\cdots\psi_l^{1+e_l}\lambda_g$ with all $e_i>0$, those with no factor $\psi_i^0$ or $\psi_i^1$, are uniquely determined by the integrals $\langle d_1,\dots,d_k\rangle_g$ with $\sum_j d_j = 2g-3$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.3, Proposition 3, pp. 110–111).
- Prove that for $g\ge2$ the identities $\int_{\overline{\mathcal{M}}_{g,n}}\psi_1^{d_1}\cdots\psi_n^{d_n}\lambda_g=\binom{2g-3+n}{d_1,\dots,d_n}\int_{\overline{\mathcal{M}}_{g,1}}\psi_1^{2g-2}\lambda_g$ for all $n\ge1$ and $d_1+\dots+d_n=2g-3+n$ are equivalent to $\langle d_1,\dots,d_k\rangle_g = d^{k-1}\langle d\rangle_g$ for all positive $d_1,\dots,d_k$ with $\sum_j d_j = d$ (stated without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.3, (18), p. 111).
- Prove that the values $\langle d_1,\dots,d_k\rangle_g = d^{k-1}\langle d\rangle_g$, where $d=d_1+\dots+d_k$, solve all of the localization relations above (stated without proof in Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.4, (20) and (22), pp. 111–112).
- Prove that for integers $r>s>0$ the matrix $B$, with rows indexed by the monomials $m$ in $z_1,\dots,z_s$ of degree at most $r-2$ that omit at most one of the variables, columns indexed by the ordered partitions $X=(x_1,\dots,x_s)$ of $r$ into $s$ positive parts, and entries $B(m,X)=m(1/x_1,\dots,1/x_s)$, has rank equal to the number of ordered partitions of $r$ into $s$ positive parts (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.5, Lemma 4, p. 113, proved in Sections 3.2–3.3, pp. 118–121).
- Prove that for integers $r>s>0$ the matrix $B^S$, with rows indexed by the distinct symmetrizations $\mathrm{sym}(m)=\sum_{\sigma\in S_s}\sigma(m)$ of those monomials, columns indexed by the unordered partitions $P=\{p_1,\dots,p_s\}$ of $r$ into $s$ parts, and entries $B^S(\mathrm{sym}(m),P)=s!\,\mathrm{sym}(m)(1/p_1,\dots,1/p_s)$, has rank equal to the number of unordered partitions of $r$ into $s$ parts (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.5, Lemma 5, pp. 113–114).
- Prove that for every $d\ge1$ the complete system of the localization relations for this $d$, with every $\alpha$ as above, admits at most a one-dimensional space of solutions for the degree-$d$ integrals $\langle d_1,\dots,d_k\rangle_g$, those with $d_1+\dots+d_k=d$; for $d=1$ there is no relation and only the integral $\langle1\rangle_g$ (Faber and Pandharipande, 2004, arXiv:math/9908052v3, Section 2.6, Proposition 4, pp. 114–116).

## Sources

- C. Faber and R. Pandharipande, *Hodge integrals and Gromov–Witten theory*, Invent. Math. 139 (2000), Theorem 2, pp. 173–199, [https://doi.org/10.1007/s002229900028](https://doi.org/10.1007/s002229900028).
- C. Faber and R. Pandharipande, *Hodge integrals, partition matrices, and the $\lambda_g$ conjecture*, Ann. of Math. (2) 157 (2003), Theorem 1, pp. 97–124, [https://doi.org/10.4007/annals.2003.157.97](https://doi.org/10.4007/annals.2003.157.97).
- arXiv:math/9810173v1 (1998), read; published as Invent. Math. 139 (2000), 173–199.
- arXiv:math/9908052v3 (2004), read; published as Ann. of Math. (2) 157 (2003), 97–124.
