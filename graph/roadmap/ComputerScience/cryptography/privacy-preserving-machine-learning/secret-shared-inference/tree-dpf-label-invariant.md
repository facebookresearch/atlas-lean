# Label invariant along tree DPF paths

Let $n,\lambda\ge 1$, $\alpha\in\{0,1\}^n$ and $\beta\in\mathbb G$ for a finite abelian group $\mathbb G$. Take any pair of keys produced by the two-party tree DPF key generator with these parameters. For an input $x\in\{0,1\}^n$, let $(s_b^{(i)},t_b^{(i)})$ be the seed and control bit held by party $b\in\{0,1\}$ after $i$ levels of evaluation, with $i=0$ denoting the root.

For every $0\le i\le n$ the two labels satisfy the following invariant:

- If the first $i$ bits of $x$ and $\alpha$ agree, then $t_0^{(i)}\oplus t_1^{(i)}=1$. This includes the empty prefix.
- Otherwise $(s_0^{(i)},t_0^{(i)})=(s_1^{(i)},t_1^{(i)})$.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Key generation for the two-party tree DPF](tree-dpf-key-generation.md)
- [Single-input evaluation for the two-party tree DPF](tree-dpf-evaluation.md)

## Proof depends on

- [Additive secret sharing over a finite abelian group](../../security-games/probabilistic-oracle-programs/additive-secret-sharing.md)

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §3.2.1, pp. 8–9 (equal labels off the target path and correction of the two children), Figure 1, p. 10 (initialisation and updates), proof of Claim 3.7, p. 14 (control bits on the retained branch). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
