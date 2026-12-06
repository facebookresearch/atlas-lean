# Effect of one recorded presence on rarefied pan and core counts

Changing one recorded zero to one can change the rarefied pan and core by different amounts. The other selected rows must all miss the family for the pan to gain it, but must all record it for the core to gain it.

Fix a table on $N\ge1$ distinct rows and a finite catalog, with a binary observation at every entry. A family is initially recorded in $d$ rows. Change its entry in one of the other rows from zero to one, so $0\le d<N$; leave everything else unchanged. Average over the same uniform design on $k$-subsets before and after the change, $1\le k\le N$. Write $\Delta P$ and $\Delta C$ for the new minus old expected sizes of the observed union and intersection. Then

$$
\Delta P=\frac{\binom{N-d-1}{k-1}}{\binom Nk},\qquad
\Delta C=\frac{\binom d{k-1}}{\binom Nk}.
$$

A binomial coefficient is zero when its lower argument exceeds the upper one. Neither expression is a probability that a recording error occurred.

## Counting proof

Couple the two evaluations by selecting the same subset in both tables. No other family can change its contribution, and a subset omitting the changed row is unaffected. For the pan to gain one, the remaining $k-1$ rows must be drawn from the $N-d-1$ other negative rows. For the core to gain one they must be drawn from the $d$ original positive rows. Divide each favorable count by the number of equally likely subsets. Equivalently, difference the finite-average formulas at $d+1$ and $d$ using Pascal's recurrence.

## Exercise

For $N=3,d=0,k=2$, a lone new recording increases expected pan by $2/3$ but cannot increase expected core. For $d=2$ the same flip increases expected core by $2/3$ but cannot increase expected pan. At $k=1$ both changes equal $1/N$. If $k<N$ and the design gives zero mass to subsets containing the edited row, both changes are zero; the cardinality ratios no longer describe the design.

## Expansion

Statement prerequisites:

- [Observed pan and core sizes](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/pan-and-core-genome-size-curves.md)
- [Finite-subset average of pan and core](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/expect-pan-core.md)

Proof prerequisites:

- [Observed pan and core sizes](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/pan-and-core-genome-size-curves.md)
- [Finite-subset average of pan and core](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/expect-pan-core.md)

## Sources

- Colwell et al. (2012), [sample-based rarefaction, Eq. (17)](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf), give the union term being differenced.
- Penn State STAT 414, [Lesson 7, Definition 7.4](https://online.stat.psu.edu/stat414/Lesson07), gives the all-success and all-failure probabilities as endpoints of the hypergeometric law.
- Grassl and Levin, *More Discrete Mathematics via Graph Theory*, [§2.2, “Proofs in Combinatorics,” Pascal recurrence](https://discrete.openmathbooks.org/more/mdm/sec_basic-proofs.html), supplies the difference of adjacent counts. The sensitivity identity is a consequence, not a fitted biological error model.
