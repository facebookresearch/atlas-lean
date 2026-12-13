# Elston–Stewart exact pedigree likelihood peeling theorem

This node covers the Elston–Stewart algorithm and likelihood factorization theorem (1971) (generalized to looped pedigrees via cutset peeling by C. Cannings, E. A. Thompson, and M. H. Skolnick, 1978). Consider a pedigree of individuals $1, \dots, n$. Its founders, the individuals whose parents are not in the pedigree, form the set $F \subseteq \{1, \dots, n\}$; every non-founder $i \notin F$ has both parents in the pedigree, its father $f(i)$ and its mother $m(i)$. Each individual has a genotype $g_i$ and a phenotype $y_i$, with founder priors $P(g_i)$ for $i \in F$, Mendelian transmission probabilities $P(g_i \mid g_{f(i)}, g_{m(i)})$ for $i \notin F$, and conditionally independent phenotype penetrances $P(y_i \mid g_i)$, so the full likelihood is the sum over all $G^n$ joint genotype assignments ($G$ genotypes per individual):

$$
L(y) = \sum_{g_1, \dots, g_n} \prod_{i \in F} P(g_i) \prod_{i \notin F} P(g_i \mid g_{f(i)}, g_{m(i)}) \prod_{i=1}^n P(y_i \mid g_i).
$$

Elston and Stewart proved that whenever the pedigree is a simple (loop-free) nuclear-family tree, summing recursively from leaves to a chosen root (peeling each nuclear family onto its connecting parent) computes the exact likelihood $L(y)$ with arithmetic complexity $O(n\, G^3)$—linear in pedigree size $n$ rather than exponential $O(G^n)$—and Cannings–Thompson–Skolnick extended exact peeling to arbitrary pedigrees with complexity exponential only in the maximum cutset (treewidth) size.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formal graphical model of a pedigree, Mendelian transmission kernels, penetrance factors, and the exact joint likelihood $L(y)$.
2. Recursive anterior/posterior peeling operators on loop-free pedigrees and proof of algebraic identity between the peeled recursion and the full sum $L(y)$.
3. Operation-count bound $O(n G^3)$ for loop-free pedigrees and cutset-size generalization (Cannings–Thompson–Skolnick) for pedigrees containing inbreeding or marriage loops.

## Sources

- R. C. Elston and J. Stewart, "A general model for the genetic analysis of pedigree data", *Human Heredity* 21 (1971), 523–542.
- C. Cannings, E. A. Thompson, and M. H. Skolnick, "Probability functions on complex pedigrees", *Advances in Applied Probability* 10 (1978), 26–61.
