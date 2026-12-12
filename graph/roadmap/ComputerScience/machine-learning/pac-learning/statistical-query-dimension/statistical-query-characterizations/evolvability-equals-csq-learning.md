# Evolvability is equivalent to correlational statistical query learning

A concept class is evolvable in Valiant's model under a fixed distribution exactly when it is learnable from correlational statistical queries, those asking only for correlations of the target with chosen functions.

Let $C$ be a class of functions $X \to \{-1,+1\}$ and $D$ a fixed distribution on $X$. A correlational statistical query (CSQ) asks for $\mathbb{E}_D[\phi(x)c^\star(x)]$ within tolerance $\tau$ for a chosen $\phi : X \to [-1,1]$. In Valiant's evolvability model, representations $r$ (polynomial-size, polynomial-time evaluable randomized functions) have performance $\operatorname{Perf}_D(r) = \mathbb{E}_D[r(x)c^\star(x)]$; in each generation a polynomial-size neighborhood of mutations of the current representation is generated, their performances are estimated from polynomially many samples, and selection with a tolerance $t$ (inverse polynomial) keeps a beneficial mutation if one exists and otherwise a neutral one. $C$ is evolvable over $D$ if for every target and $\varepsilon \in (0,1)$, starting from any representation, within polynomially many generations the performance exceeds $1 - \varepsilon$ with probability at least $1 - \varepsilon$.

**Theorem (Feldman).** For a fixed distribution $D$, $C$ is evolvable over $D$ (with the correlation performance measure) if and only if $C$ is efficiently learnable from correlational statistical queries over $D$. The equivalence holds with representation size, neighborhood size, number of generations, sample sizes and tolerances all polynomially related, as specified in the source.

## Expansion

Evolvability implies CSQ learning since selection only uses empirical performance estimates, each a correlational query. The converse simulates a CSQ algorithm by an evolutionary process whose representations encode the algorithm's state together with the answers obtained so far, using threshold-based selection to extract one bit of each query answer per stage. A good expansion adds pages for the evolvability model, the CSQ model and the simulation of a CSQ algorithm by mutations and selection.

## Depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)

## Proof depends on

- [Statistical query model with tolerance and the SQ dimension](../statistical-query-dimension.md)

## Sources

- Vitaly Feldman, *Evolvability from learning algorithms*, Proceedings of the 40th ACM Symposium on Theory of Computing (STOC 2008) (2008), Theorems 1.1 and 4.1 (equivalence of evolvability and CSQ learning). <https://doi.org/10.1145/1374376.1374465>
- Leslie G. Valiant, *Evolvability*, Journal of the ACM 56(1) (2009), Article 3 (definition of the evolvability model). <https://doi.org/10.1145/1462153.1462156>
