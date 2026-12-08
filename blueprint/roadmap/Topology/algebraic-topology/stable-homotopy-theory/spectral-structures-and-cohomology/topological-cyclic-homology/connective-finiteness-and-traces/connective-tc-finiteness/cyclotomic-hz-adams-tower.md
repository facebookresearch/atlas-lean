# The cyclotomic HZ Adams tower

For a connective p-complete X∈CycSp, set X_0=X and X_{r+1}=fib(X_r→X_r⊗HZ^triv). Each X_r is p-complete and has r-connective underlying spectrum; X_r/X_{r+1} is an HZ^triv-module. For $r\ge 0$, the quotient map $X\to X/X_{r+1}$ induces isomorphisms on $\pi_i$ for every $i\le r$.

## Proof sketch

Use the coaugmentation S→HZ and its connective fiber to form the tower in the cyclotomic category. Tensor connectivity gives the r-connectivity bound. The p-completeness of every X_r requires the additional argument using finiteness of positive stable sphere homotopy groups, as explicitly invoked in CMM Remark2.14; connectivity alone does not supply it. The successive quotient is the HZ^triv-module X_r⊗HZ^triv. The fiber of the quotient map $X\to X/X_{r+1}$ is $X_{r+1}$, which is $(r+1)$-connective; the homotopy exact sequence gives the stated range. Keep the chosen coefficient spectrum and coherent module comparisons explicit.

## Depends on

- [Connective cyclotomic spectra](../cyclotomic-module-structures/connective-cyclotomic-subcategory.md)
- [The trivial cyclotomic spectrum functor](../cyclotomic-module-structures/trivial-cyclotomic-spectrum-functor.md)
- [Modules over the trivial integral cyclotomic spectrum](../cyclotomic-module-structures/trivial-hz-cyclotomic-modules.md)
- [P-complete objects in a stable category](../../../../stable-structure/stable-limits-and-exactness/p-complete-stable-category.md)

## Proof depends on

- [stable spectral cofiber fiber comparison](../../genuine-tc-comparisons/stable-spectral-cofiber-fiber-comparison.md)
- [Modules over the trivial integral cyclotomic spectrum](../cyclotomic-module-structures/trivial-hz-cyclotomic-modules.md)

## Expansion

Construct the Eilenberg–MacLane coefficient, coherent module, and tensor-connectivity inputs. Prove $p$-completeness of each stage by the finite positive stable homotopy groups of the sphere and the completion argument of Remark 2.14.

## Sources

- Dustin Clausen, Akhil Mathew and Matthew Morrow, *K-theory and topological cyclic homology of henselian pairs*, J. Amer. Math. Soc. 34 (2021), 411–473 — [published article](https://doi.org/10.1090/jams/961), Remark 2.14, pp. 421–422.
