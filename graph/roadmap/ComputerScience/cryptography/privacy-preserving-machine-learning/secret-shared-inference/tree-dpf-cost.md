# Key length and generator calls for the two-party tree DPF

Use the two-party tree DPF without early termination, with $n\ge 1$ input bits, security parameter $\lambda\ge 1$, a generator $G$ taking $\lambda$ bits to $2(\lambda+1)$ bits and a pseudorandom conversion $C$ into the finite abelian group $\mathbb G$. Put $u=|\mathbb G|$. Count the final group element by its number in $\lceil\log_2 u\rceil$ bits, with the public parameters given separately.

For every target $\alpha\in\{0,1\}^n$ and value $\beta\in\mathbb G$, the length in bits of **each** key is

$$
n(\lambda+2)+\lambda+\lceil\log_2 u\rceil.
$$

The tree levels use $2n$ invocations of $G$ in key generation and $n$ in one party's evaluation on any one input. Counting also the two conversions in key generation and the one conversion in evaluation, the respective upper bounds are

$$
2(n+q)\quad\text{and}\quad n+q,\qquad
q=\left\lceil\frac{\log_2 u}{\lambda+2}\right\rceil,
$$

when one conversion uses at most $q$ invocations of $G$. These totals are conditional on that call count and say nothing about the security of the conversion, which is the separate requirement of [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md); in particular they do not depend on the conversion width $\mu$ there beyond the assumed call count. For the one-element group the final word takes zero bits and $q=0$.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md)
- [Key generation for the two-party tree DPF](tree-dpf-key-generation.md)
- [Single-input evaluation for the two-party tree DPF](tree-dpf-evaluation.md)

## Proof depends on

None.

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §3.2.2, Theorem 3.3 and footnote 2, p. 9 (key length, fixed root bits and total bounds), Figure 1, p. 10 (key fields, tree calls and conversions), Figure 3, p. 16 (conversion cases). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
