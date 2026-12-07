# Exact expected quartet distance of completions

This page is about two labellings of one phylogenetic tree that agree on a fixed set of pinned leaves and place the other taxa uniformly at random. It asks how the expected quartet distance of the two labellings can be written exactly in terms of how the pinned taxa sit relative to the free leaves.

**Setting.** A phylogenetic tree $T$ of order $n$ is an unrooted tree with $n$ leaves whose internal vertices have degree 3, and $\mathcal{L}(T)$ is its set of leaves. A labelling assigns the taxa $[n]=\{1,\dots,n\}$ bijectively to the leaves. A labelled tree displays exactly $\binom n4$ quartets $[ab|cd]$, which are the induced topologies on the four-taxon sets. We write $[ab|cd]$ when an edge separates $\{a,b\}$ from $\{c,d\}$. The **quartet distance** $qd(T_1,T_2)$ of two labelled trees is $\binom n4$ minus the number of quartets displayed by both.

**Partial information.** Fix $S\subseteq\mathcal{L}(T)$ with $|S| = k$ and a labelling $T(S)$ of $S$ by the taxa $[k]$, which are the *pinned* taxa. The leaves in $\mathcal{L}(T)\setminus S$ are *free*. A *completion* places the remaining $n-k$ taxa on $\mathcal{L}(T)\setminus S$. Let $X_{T(S)} = qd(T_1,T_2)$ for two independent uniform completions $T_1,T_2$, and let $\mathbb{E}[X_{T(S)}]$ be its expectation. Equivalently, with $T_1$ fixed, $X_{T(S)}$ is the sum, over the $\binom n4$ quartets $q$ displayed by $T_1$, of the indicator that $T_2$ does not display $q$. The *type* of $q$ is the number $i$ of pinned taxa in $q$, and $q$ *contributes* the expectation of its indicator.

For pinned taxa $a,b\in[k]$, $p_{a,b}$ is the fraction of the $\binom{n-k}{2}$ pairs of free leaves that would separate $a$ from $b$ in the induced quartet. This means that when two free taxa $x,y$ are placed on the pair, $a$ and $b$ are not on the same side of the quartet on $\{a,b,x,y\}$. For pinned taxa $a,b,c\in[k]$, $p_{ab|c}$ is the fraction of the $n-k$ free leaves which, when they carry a free taxon $x$, induce $[ab|cx]$. The fractions $p_{ac|b}$ and $p_{bc|a}$ are defined in the same way, so $p_{ab|c}+p_{ac|b}+p_{bc|a}=1$. The sums below run over unordered pairs and triples of pinned taxa.

**Lemma.** Let $T(S)$ be a partial labelling with $|S| = k$. Split quartets by the number $i$ of pinned taxa they contain. Types $i=0,1$ contribute $\frac23$ each, type 4 contributes 0, and

$$\mathbb{E}[X_{T(S)}] = \tfrac23\tbinom{n-k}{4} + \tfrac23 k\tbinom{n-k}{3} + \tbinom{n-k}{2}\sum_{\{a,b\}\subseteq[k]}\bigl(2p_{a,b} - \tfrac32p_{a,b}^2\bigr) + 2(n-k)\sum_{\{a,b,c\}\subseteq[k]}\bigl(p_{ab|c}p_{ac|b} + p_{ab|c}p_{bc|a} + p_{ac|b}p_{bc|a}\bigr).$$

## Depends on

- [Four-taxon subsets](../../../../splits-and-quartets/quartet-support-and-determination-of-trees-by-qu/quartets.md)

## Proof depends on

None.

## Proof sketch

Fix one completion and randomize the other. A type-1 quartet $[ax|yz]$ is matched with probability $\frac13$ given the three free leaves, by symmetry. For a type-2 pair $a,b$, a quartet $[ab|xy]$ fails with probability $p_{a,b}$, and a quartet $[ax|by]$ fails with probability $1 - p_{a,b}/2$. Summing over the $N_{a,b} = p_{a,b}\binom{n-k}{2}$ separating pairs gives $\binom{n-k}{2}(2p_{a,b} - \frac32 p_{a,b}^2)$. Type-3 terms are handled the same way.

## Sources

- Sagi Snir, Osnat Weissberg and Raphael Yuster, "On the quartet distance given partial information", *Journal of Graph Theory* 100 (2022), 252–269, <https://doi.org/10.1002/jgt.22776>. Preprint version: arXiv:2111.13101 (2021), Section 3.1, formula (1), <https://doi.org/10.48550/arXiv.2111.13101>.
