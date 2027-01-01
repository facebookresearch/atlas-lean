# A permutation-corrected lower-bound estimate of the fraction of genes downregulated

**Definition (after Grimson et al., Experimental Procedures, “Array Experiments” and “Calculating the Fraction of Genes Downregulated”).** Fix a microRNA and a canonical site type. Let $G$ be the finite set of all measured genes included in the array analysis. Take $A$ as a preclassified input cohort for the specified comparison, with its full eligibility and exclusion criteria applied; site type alone does not determine membership. Let $B$ be the comparison group of genes with no canonical site for that microRNA. Take $A$ and $B$ to be nonempty disjoint subsets of $G$. For every $g \in G$, let $x_g \in \mathbb R$ be the measured expression change, with smaller values indicating stronger downregulation. For $S \in \{A,B\}$ and $t \in \mathbb R$, define the empirical cumulative distribution and the observed gap by

$$
F_S(t)=\frac{|\{g \in S : x_g \le t\}|}{|S|}, \qquad D=\max_{t \in \mathbb R}\bigl(F_A(t)-F_B(t)\bigr).
$$

The maximum is attained because the two empirical distributions are step functions with finitely many jumps.

The paper describes shuffling values across all genes while retaining group sizes. Here we interpret that pool as $G$ and hold the two cohorts fixed. Grimson et al. specify 100 random shuffles and a median correction without detailing the sampling law or the convention for an even sample. To make the definition precise, use 100 independent uniformly random permutations $\pi_1,\ldots,\pi_{100}$ of $G$. For each $i \in \{1,\ldots,100\}$, define

$$
F_S^{(i)}(t)=\frac{|\{g \in S : x_{\pi_i(g)} \le t\}|}{|S|}, \qquad D_i=\max_{t \in \mathbb R}\bigl(F_A^{(i)}(t)-F_B^{(i)}(t)\bigr).
$$

Writing $D_{(1)} \le \cdots \le D_{(100)}$ for the shuffled gaps in sorted order, use the midpoint of the two central values as the median. The corrected gap is

$$
D-\operatorname{median}(D_1,\ldots,D_{100})=D-\frac{D_{(50)}+D_{(51)}}{2}.
$$

The corrected gap is a Monte Carlo statistic: its value depends on the sampled permutations. Grimson et al. use it as a lower-bound estimate of the fraction of genes downregulated. It summarizes the group distributions rather than identifying which individual genes were downregulated.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Grimson, K. K.-H. Farh, W. K. Johnston, P. Garrett-Engele, L. P. Lim, and D. P. Bartel, “MicroRNA targeting specificity in mammals: determinants beyond seed pairing,” *Molecular Cell* 27(1):91–105 (2007). DOI 10.1016/j.molcel.2007.06.017. Experimental Procedures, “Array Experiments” (selection of measured genes and site classes) and “Calculating the Fraction of Genes Downregulated” (cumulative gap, shuffles, and median correction). https://pmc.ncbi.nlm.nih.gov/articles/PMC3800283/
