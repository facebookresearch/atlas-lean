# Triplet topology error rate

Nielsen, Vaughn and Deng (§3.3 and Fig. 3(C)) measure triplet topology error by the proportion of incorrectly inferred rooted triplets. The review does not specify how to compare unresolved triplets or how to aggregate across genomic positions. The definition below makes both choices explicit: it treats two unresolved triplets as agreeing and evaluates the rate at one position.

**Definition.** Fix a genomic position $x$ at which the [parent graphs](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/graph-at.md) of the simulated and inferred tree-sequence tables give rooted local trees $T$ and $\widehat T$, respectively, on the same finite leaf-label set $L$ with $|L|\ge 3$.

For a triple $A=\{a,b,c\}\subseteq L$ and either tree $U$, let $v$ be the most recent common ancestor of all three leaves in $U$. Define the induced rooted triplet topology $\tau_U(A)$ by its resolved pair: it is $\{a,b\}$ if the most recent common ancestor of $a,b$ is a strict descendant of $v$, and likewise for the other two pairs. At most one pair meets this condition in a rooted tree. If no pair meets it, set $\tau_U(A)=\varnothing$, denoting an unresolved triplet. Thus two unresolved triplets agree, whereas a resolved and an unresolved triplet disagree.

The triplet topology error rate at $x$ is

$$
\frac{\#\{A\subseteq L:\ |A|=3,\ \tau_T(A)\ne\tau_{\widehat T}(A)\}}{\binom{|L|}{3}}.
$$

The denominator counts unordered triples at this one position; the definition does not average across positions. A difference in node ages alone does not count as a topology error.

## Depends on

- [Parent graph of tree sequence tables at a position](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/graph-at.md)

## Sources

- R. Nielsen, A. H. Vaughn and Y. Deng, Inference and applications of ancestral recombination graphs, Nat. Rev. Genet. 26 (2025), 47–58, §3.3 and Fig. 3(C). <https://doi.org/10.1038/s41576-024-00772-4>
