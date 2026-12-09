# Effect of one recorded presence on rarefied pan and core counts

Changing one recorded zero to one can change the rarefied pan and core by different amounts.

Fix a table on $N\ge1$ distinct rows and a finite catalog, with a binary observation at every entry. A family is initially recorded in $d$ rows. Change its entry in one of the other rows from zero to one, so $0\le d<N$; leave everything else unchanged. Average over the same uniform design on $k$-subsets before and after the change, $1\le k\le N$. Write $\Delta P$ and $\Delta C$ for the new minus old expected sizes of the observed union and intersection. Then

$$
\Delta P=\frac{\binom{N-d-1}{k-1}}{\binom Nk},\qquad
\Delta C=\frac{\binom d{k-1}}{\binom Nk}.
$$

A binomial coefficient is zero when its lower argument exceeds the upper one. Neither expression is a probability that a recording error occurred.

## Sources

- Colwell et al. (2012), [sample-based rarefaction, Eq. (17)](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf), give the union term being differenced.
- Penn State STAT 414, [Lesson 7, Definition 7.4](https://online.stat.psu.edu/stat414/Lesson07), gives the all-success and all-failure probabilities as endpoints of the hypergeometric law.
- Grassl and Levin, *More Discrete Mathematics via Graph Theory*, [§2.2, “Proofs in Combinatorics,” Pascal recurrence](https://discrete.openmathbooks.org/more/mdm/sec_basic-proofs.html), supplies the difference of adjacent counts. The sensitivity identity is a consequence, not a fitted biological error model.
