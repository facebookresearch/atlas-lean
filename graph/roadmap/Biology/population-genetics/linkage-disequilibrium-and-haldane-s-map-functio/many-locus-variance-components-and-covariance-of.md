# Many-locus variance components and the covariance of relatives

Let $L\ge1$ and, for each locus $k\in\{1,\dots,L\}$, let $\mathcal A_k$ be a finite allele set with allele frequencies $p_k$. An individual's genotype is $g=((x_1,y_1),\dots,(x_L,y_L))$, with $x_k$ its maternal and $y_k$ its paternal allele at locus $k$. Assume Hardy–Weinberg proportions at every locus and linkage equilibrium in the strong sense that the $2L$ alleles $x_1,y_1,\dots,x_L,y_L$ are independent, with $x_k$ and $y_k$ distributed as $p_k$. Let $G=\gamma(g)$ be a genotypic value, where $\gamma$ is real valued and symmetric in $(x_k,y_k)$ at each locus but otherwise arbitrary (arbitrary epistasis), and put $\mu=\mathbb E G$.

At one locus, the symmetric functions of $(x_k,y_k)$ split orthogonally in $L^2$ into the constants, the additive functions $\alpha(x_k)+\alpha(y_k)$ with $\mathbb E\,\alpha(x_k)=0$, and the dominance functions $\delta(x_k,y_k)$ with $\mathbb E[\delta\mid x_k]=\mathbb E[\delta\mid y_k]=0$. For each labelling $c:\{1,\dots,L\}\to\{0,\mathrm A,\mathrm D\}$, let $H_c$ be the span of the products $\prod_k\phi_k$ in which $\phi_k$ is constant, additive or dominance at locus $k$ according as $c(k)=0,\mathrm A,\mathrm D$. Then the spaces $H_c$ are mutually orthogonal and together span all symmetric functions of $g$. Let $0$ denote the all-zero labelling and $G_c$ the orthogonal projection of $G$ on $H_c$. For nonnegative integers $i,j$, put

$$V_{ij}=\sum_{c:\ |c^{-1}(\mathrm A)|=i,\ |c^{-1}(\mathrm D)|=j}\operatorname{Var}(G_c)\qquad(\text{also written }V_{A^iD^j}).$$

Then

$$G=\mu+\sum_{c\ne0}G_c,\qquad\operatorname{Var}G=\sum_{i+j\ge1}V_{ij},$$

with $V_{ij}=0$ whenever $i+j>L$. In particular $(L,V)$ are Cockerham–Kempthorne components.

Now let $X$ and $Y$ be two non-inbred relatives in this population: each genotype has the law above; at every locus the number of alleles of $X$ identical by descent with alleles of $Y$ is $0$, $1$ or $2$ with probabilities $k_0,k_1,k_2$, the same at every locus; the identity states at distinct loci are independent (unlinked loci); and, given the identity states, alleles that are not identical by descent are independent draws from $p_k$. For $Z\in\{X,Y\}$, write $G_Z$ and $G_{c,Z}$ for the values of $G$ and $G_c$ at the genotype of $Z$. Put $2\varphi=k_1/2+k_2$ (twice the kinship coefficient) and $\Delta=k_2$. Then

$$\operatorname{Cov}(G_X,G_Y)=\sum_{i+j\ge1}(2\varphi)^i\,\Delta^j\,V_{ij},$$

that is, the covariance is the Cockerham form $\mathrm{Cov}(2\varphi,\Delta)$ of these components. For $L=1$ this is the single-locus covariance between relatives in Cockerham form; for parent and offspring ($k_1=1$) it gives $\sum_{i\ge1}2^{-i}V_{i0}$, whose one-locus case is the parent–offspring covariance $V_A/2$, where $V_A$ is the additive variance.

## Depends on

- [Multilocus genotype frequency under linkage equilibrium](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/geno-freq.md)
- [Mean product of genotypic values of two relatives](../../quantitative-genetics/covariance-between-relatives/rel-prod.md)
- [Additive genetic variance](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/add-var.md)
- [Cockerham–Kempthorne variance components](../../quantitative-genetics/covariance-between-relatives/cockerham-components.md)
- [Genetic covariance of relatives in Cockerham form](../../quantitative-genetics/covariance-between-relatives/cov.md)

## Proof depends on

- [Decomposition of the genotypic value](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/genotypic-value-eq.md)
- [Average effects have mean zero](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/sum-mul-avg-effect.md)
- [Orthogonality of dominance deviations in the first allele](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/sum-mul-dom-dev-left.md)
- [Orthogonality of dominance deviations in the second allele](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/sum-mul-dom-dev-right.md)
- [Dominance variance](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/dom-var.md)
- [Fisher's variance decomposition](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/gen-var-eq-add-var-add-dom-var.md)
- [A product basis for the tensor product of free modules](../../../LinearAlgebra/multilinear-algebra/base-change-and-hom-comparisons-for-tensor-products/tensor-products-and-extension-of-scalars/tensor-products-of-modules/basis.md)
- [The inner product on two pure tensors](../../../Analysis/hilbert-spaces/inner-products-of-pure-tensors/the-inner-product-on-two-pure-tensors.md)
- [The integral of a product of independent functions](../../../Probability/foundations/independence-and-zero-one-laws/the-integral-of-a-product-of-independent-functio/the-integral-of-a-product-of-independent-functio.md)
- [Covariance between relatives](../../quantitative-genetics/covariance-between-relatives/rel-cov-eq.md)
- [Single-locus model as Cockerham components](../../quantitative-genetics/covariance-between-relatives/to-components.md)
- [Single-locus covariance between relatives in Cockerham form](../../quantitative-genetics/covariance-between-relatives/rel-cov-eq-cov.md)
- [Parent–offspring covariance is half the additive variance](../../quantitative-genetics/fisher-s-decomposition-of-genetic-variance/cov-parent-offspring-eq.md)
- [Multi-allelic linkage disequilibria after $t$ generations](linkage-diseq-iterate-2.md)

## Expansion

- The orthogonal projections of a symmetric one-locus genotypic value onto the constant, additive and dominance subspaces are its mean, the sum of the two average effects and the dominance deviation, respectively.
- Under the product law of the $2L$ alleles, multiplication identifies the tensor product of the symmetric one-locus $L^2$ spaces isometrically with the symmetric genotype space. Its orthogonal summands are the $H_c$.
- For symmetric functions $u,v$ at one locus, let $u_X,v_Y$ be their values on the respective genotypes there. The pairing $\mathbb E[u_X v_Y]$ vanishes between distinct summands and equals the $L^2$ inner product times $1$, $k_1/2+k_2$ or $k_2$ on the constant, additive or dominance summand, respectively.
- For labellings $c,c'$, the covariance $\operatorname{Cov}(G_{c,X},G_{c',Y})$ vanishes if $c\ne c'$. If $c=c'$ and $c$ has $i$ additive and $j$ dominance loci, it equals $(2\varphi)^i\Delta^j\operatorname{Var}(G_c)$.
- For $L=2$ and the additive-by-additive labelling $c=(\mathrm A,\mathrm A)$, the contribution is $\operatorname{Cov}(G_{c,X},G_{c,Y})=(2\varphi)^2V_{20}$.
- The projected variances define Cockerham–Kempthorne components of order $L$: $V_{ij}\ge0$, $V_{00}=0$ and $V_{ij}=0$ for $i+j>L$. Their Cockerham form equals the covariance under the stated identity-by-descent law.

## Sources

- C. C. Cockerham, *Partitioning hereditary variance with epistasis* (1954), and O. Kempthorne, *The correlation between relatives in a random mating population* (1954), Cockerham 1954; Kempthorne 1954, as cited.
- D. S. Falconer and T. F. C. Mackay, *Introduction to Quantitative Genetics*, 4th ed., 1996, variance components.
