# Converting a tree DPF seed to a group element

Let $\lambda\ge 1$ be the seed length and let $\mathbb G$ be the finite abelian output group of a distributed point function (DPF), given as a product of cyclic groups. Write $u=|\mathbb G|$ and use a fixed numbering of the group elements from $0$ to $u-1$.

The tree construction takes a polynomial-time map $C=\mathrm{Convert}_{\mathbb G}:\{0,1\}^\lambda\to\mathbb G$. Its security requirement is that a uniformly random seed passed through $C$ give an output computationally indistinguishable from a uniform element of $\mathbb G$ against nonuniform distinguishers. This is a requirement on the map, not on the length of its output relative to $\lambda$.

Figure 3 specifies the following choices for a seed $s$, using a pseudorandom generator for the branches that need an expansion:

- For $u=2^m$ with $0\le m\le\lambda$, use the first $m$ bits of $s$ as the element number. For $m=0$ this selects the sole element.
- For $u=2^m$ with $m>\lambda$, take the first $m$ bits of a generator output of length $m+\lambda$ on $s$.
- Otherwise, take a generator $\{0,1\}^\lambda\to\{0,1\}^{\mu}$, interpret its output on $s$ as an integer and use its residue modulo $u$ as the element number. Figure 3 does not fix the output width $\mu$; it is a parameter of the conversion.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Pseudorandomness relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgindistinguishable.md)
- [Computational indistinguishability of distribution ensembles](../../security-games/computational-indistinguishability-of-ensembles/computational-indistinguishability-of-ensembles.md)
- [Security against adversaries with advice (nonuniform security)](../../security-games/computational-indistinguishability-of-ensembles/security-against-adversaries-with-advice.md)

## Proof depends on

None.

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §2, pp. 4–5 (representation and algorithms), Figure 1, p. 10 and Claim 3.8, p. 14 (conversion requirement), Figure 3, p. 16 (cases). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
