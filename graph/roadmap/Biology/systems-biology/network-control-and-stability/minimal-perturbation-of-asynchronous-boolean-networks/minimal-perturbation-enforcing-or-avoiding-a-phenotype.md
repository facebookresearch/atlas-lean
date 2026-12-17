# Minimal perturbation enforcing or avoiding a phenotype

Let a gene regulatory network on $n$ genes have Boolean regulation functions, updated **asynchronously**: at each step one regulation function acts, so a global state can have several successors. Its state graph $G = (V,E)$ has the $|V| = 2^n$ global states as nodes and an edge $(a,b)$ whenever some regulation function acting in $a$ yields $b$.

A **perturbation** $P$ is a set of operations on genes, each either an *activation* (gene fixed at level $1$) or a *repression* (gene fixed at level $0$); $|P|$ is its size. An edge of $G$ **contradicts** $P$ if it leads to a state in which an activated gene is at $0$ or a repressed gene is at $1$. Given a set of initial states $A$ and a set of states $B \supseteq A$, the network under $P$ has **phenotype $B$** with respect to $A$ if every trajectory from every (perturbed) initial state stays in $B$; it **avoids** a prohibited phenotype $B$ if no such trajectory enters $B$.

**Proposition.** Let $A_P$ be $A$ with activated genes set to $1$ and repressed genes set to $0$, and let $G_P$ be $G$ with all edges contradicting $P$ removed. Then $P$ enforces phenotype $B$ if and only if no state of $V \setminus B$ is reachable from $A_P$ in $G_P$, and $P$ avoids the prohibited phenotype $B$ if and only if no state of $B$ is reachable from $A_P$ in $G_P$. Testing all perturbations of size $i = 0,1,\dots,k$ in increasing order with one breadth-first search each (from a super-source joined to $A_P$ to a super-sink joined from the target states) finds a minimum-size perturbation, or certifies that none of size $\leq k$ exists, in time

$$O\bigl(2^k n^k (|V| + |E|)\bigr),$$

polynomial in the size of the state graph for fixed $k$. In the Petri net that encodes each gene by a pair of complementary places, with the fixed places marked and the transitions that would produce a contradicting place removed, ordinary firing from the encoded states of $A_P$ reaches exactly the encodings of the states reachable from $A_P$ in $G_P$.

## Remarks

The source's claims beyond the statement above. Results, "Algorithm": the graph that the unfolding algorithm produces can be far smaller than the complete state graph.

## Sources

- G. Karlebach, R. Shamir, "Minimally perturbing a gene regulatory network to avoid a disease phenotype: the glioma network as a test case", *BMC Systems Biology* 4 (2010) 15. Results, "Algorithm": the asynchronous GRN model and state graph (Figure 1), perturbations and the minimal-perturbation algorithm with its running time, and the Petri net encoding and unfolding (Figures 2–3); Results, "A Test Case": glioma test case. <https://doi.org/10.1186/1752-0509-4-15>. PMCID: PMC2851584.
