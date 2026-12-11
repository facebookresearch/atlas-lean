# Cost of a gene substitution under haploid selection

Consider two types A and a, which are alleles in a haploid population, genotypes of clonal or self-fertilizing organisms, or types of maternally inherited cytoplasm, under [haploid selection](select.md) in which $1-k$ of a survive for every one of A, where $0<k\le1$. Let the $n$th generation, before selection, have frequencies $p_n$ of A and $q_n$ of a, with $p_n+q_n=1$ and $p_0>0$, so that

$$q_{n+1}=\frac{(1-k)\,q_n}{1-kq_n}.$$

The fraction of selective deaths in the $n$th generation is $d_n=kq_n$, and the total of these fractions over all generations is

$$D=k\sum_{n=0}^{\infty}q_n.$$

Then $D$ is finite, and for each fixed $p_0$,

$$D=-\ln p_0+O(k)\qquad(k\to0).$$

## Remarks

The page assumes that $p_0$ is fixed as $k\to0$. Haldane derives (3) "When $k$ is small, taking a generation as a unit of time" (p. 515); his (4), below, shows that for fixed $p_0$ the $O(k)$ term is $\tfrac12k(1-p_0+\ln p_0)+O(k^2)$, whose coefficient $\tfrac12(1-p_0+\ln p_0)$ is unbounded as $p_0\to0$. The page also assumes $0<k\le1$; Haldane gives no range for $k$ in this section and treats $k=1$ on p. 516. He refines the approximation to

$$D=\bigl(1-\tfrac12k-\tfrac1{12}k^2\bigr)\ln(p_0^{-1})+\tfrac12k-\bigl(\tfrac12k-\tfrac1{12}k^2\bigr)p_0+O(k^3)+O(k^2p_0^2),$$

his (4), and notes that if $k$ is small $D$ is almost independent of $k$, while if $k$ is large $D$ is less than $-\ln p_0$; when $k=1$, so that a has fitness zero, $D=q_0$, since selection is complete after one generation. With $p_0=10^{-4}$, $D=9.2$ provided selection is slow. He concludes that "when selection is fairly slow, the total number of selective deaths over all generations is usually 5–15 times the total number in the population in each generation" (p. 516), and calls $\ln((1-q_2)/(1-q_1))+O(k)$ the cost of changing $q$ from $q_1$ to $q_2$ when $k$ is small and varies during selection.

See also [Closed form for repeated haploid selection](../../haploid-selection-and-multiplicative-fitnesses/iterate-select.md).

## Proof sketch

Haldane's argument (pp. 515–516). For $0<k<1$ the recursion gives $q_n=q_0(1-k)^n/\bigl(p_0+q_0(1-k)^n\bigr)$, which tends to zero with $(1-k)^n$, so $D$ is finite; Haldane writes this as $q_n=[1+(1-k)^{-n}(q_0^{-1}-1)]^{-1}$, which needs $q_0>0$. For $k=1$, selection is complete after one generation: $q_n=0$ for $n\ge1$, so $D=q_0$ (p. 516). When $k$ is small, $dq/dt=-kq(1-q)$ approximately, taking a generation as the unit of time, and, approximately, $D=k\int_0^\infty q\,dt=\int_0^{q_0}dq/(1-q)=-\ln p_0+O(k)$, his (3). For greater accuracy he uses

$$\int_{q_{n+1}}^{q_n}\frac{dq}{1-q}=\ln\Bigl(\frac{1-q_{n+1}}{1-q_n}\Bigr)=-\ln(1-kq_n)=kq_n+\tfrac12k^2q_n^2+\tfrac13k^3q_n^3+\cdots,$$

subtracts suitable terms from the integrand, so that

$$\int_{q_{n+1}}^{q_n}\bigl[\bigl(1-\tfrac12k-\tfrac1{12}k^2\bigr)(1-q)^{-1}+\tfrac12k+\tfrac1{12}k^2-\tfrac16k^2q\bigr]\,dq=kq_n+O(k^4),$$

and sums over $n$, which gives (4).

## Depends on

- [One generation of haploid selection](select.md)

## Proof depends on

- [Closed form for repeated haploid selection](../../haploid-selection-and-multiplicative-fitnesses/iterate-select.md)

## Sources

- J. B. S. Haldane, "The cost of natural selection", *Journal of Genetics* 55 (1957), 511–524, <https://doi.org/10.1007/BF02984069>, read in the scan of the Indian Academy of Sciences, <https://www.ias.ac.in/article/fulltext/jgen/055/03/0511-0524>: section "Selection in haploid, clonal, or self-fertilizing organisms, or for maternally inherited cytoplasmic characters", pp. 514–516, (1)–(4) and the paragraphs after (4) on p. 516.
