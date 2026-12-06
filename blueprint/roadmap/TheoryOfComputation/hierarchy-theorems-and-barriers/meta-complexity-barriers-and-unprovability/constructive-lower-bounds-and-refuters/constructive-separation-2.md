# Constructive separations

Let $\mathcal{D} \in \{\mathsf{P}, \mathsf{BPP}, \mathsf{ZPP}\}$,
let $f : \{0,1\}^* \to \{0,1\}$, and let $\mathcal{C}$ be a complexity class. There is a
$\mathcal{D}$-constructive separation of $f \notin \mathcal{C}$ when for every algorithm $A$
computable in $\mathcal{C}$ there is a refuter for $f$ against $A$ computable in $\mathcal{D}$.
The refuter may depend on $A$.

An algorithm in $\mathcal{C}$, randomized ones having bounded probability gap, is recorded by the
decision problem $x \mapsto A(x)$ it computes, $A(x)$ being the answer output with probability
at least $2/3$; the source's typical classes $\mathcal{C}$ (such as $\mathsf{P}$,
$\mathsf{BPP}$, $\mathsf{ZPP}$, $\mathsf{NP}$, $\mathsf{PSPACE}$ or $\mathsf{EXP}$) are sets of
such decision problems, and the definition is stated here for every set of decision problems.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), DOI 10.46298/theoretics.24.3, arXiv:2203.14379v5, Definition 1.1.
