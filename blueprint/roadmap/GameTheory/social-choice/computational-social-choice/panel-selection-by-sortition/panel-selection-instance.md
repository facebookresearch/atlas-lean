# Panel selection instances and probability allocations

A *panel selection instance* consists of a finite pool $N$ of $n$ people, a panel size $k$ with $1 \le k \le n$, a finite set of *features* (each person has one value in each of several *feature categories*, such as gender or age group), and for each feature $f$ a lower quota $\ell_f$ and an upper quota $u_f$. A *panel* is a set $P \subseteq N$ with $|P| = k$ that is *quota-compliant*: for every feature $f$, the number of members of $P$ having $f$ lies in $[\ell_f, u_f]$. A *selection algorithm* outputs a random panel; its *output distribution* on an instance is the distribution of that panel, and the *selection probability* of $i \in N$ is the probability that $i$ belongs to it. The map $i \mapsto$ (selection probability of $i$) is the *probability allocation*. A *fairness measure* maps probability allocations to real scores, and an algorithm is *optimal* for it if on every instance its probability allocation scores at least as high as that of any other algorithm. The *leximin* order compares two probability allocations by sorting each in increasing order and comparing the sorted vectors lexicographically; a leximin-optimal allocation first maximizes the smallest selection probability, then the second smallest, and so on.

## Depends on

None.

## Proof depends on

None; this page states definitions, which have no proof.

## Sources

- B. Flanigan, P. Gölz, A. Gupta, B. Hennig and A. D. Procaccia, "Fair algorithms for selecting citizens' assemblies", *Nature* 596 (2021), 548–552, <https://doi.org/10.1038/s41586-021-03788-6> (open access Version of Record). Section "Formulating the optimization task" (panels, output distribution, selection probability, probability allocation, fairness measure, optimality) and "Deployable selection algorithm" (leximin). The formal model of Supplementary Information section 2 was not obtained.
