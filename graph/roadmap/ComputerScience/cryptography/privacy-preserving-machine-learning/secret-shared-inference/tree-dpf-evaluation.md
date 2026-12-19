# Single-input evaluation for the two-party tree DPF

Let $n,\lambda\ge 1$. Use the generator $G$, finite abelian output group $\mathbb G$ and seed conversion $C$ of key generation. For party $b\in\{0,1\}$, a key $K_b=(s^{(0)},W_1,\ldots,W_{n+1})$ and an input $x\in\{0,1\}^n$, the algorithm $\mathrm{Eval}^{\bullet}(b,K_b,x)$ sets $t^{(0)}=b$.

At each level $i=1,\ldots,n$, read $W_i=(w,c_0,c_1)$ and parse $G(s^{(i-1)})$ into two seed-bit pairs $(a_0,v_0),(a_1,v_1)$. The seeds and $w$ have $\lambda$ bits each. For $d=x_i$, the next label is

$$
(s^{(i)},t^{(i)})=
(a_d\oplus t^{(i-1)}w,\ v_d\oplus t^{(i-1)}c_d).
$$

Thus a control bit of one applies both exclusive-or corrections and a bit of zero applies neither. The output share in $\mathbb G$ is

$$
(-1)^b\bigl(C(s^{(n)})+t^{(n)}W_{n+1}\bigr),
$$

where the group correction is included only for $t^{(n)}=1$.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md)
- [Key generation for the two-party tree DPF](tree-dpf-key-generation.md)

## Proof depends on

None.

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §2, pp. 4–5 (domains and additive outputs), §3.2.2, Figure 1, p. 10 (evaluation, steps 1–10). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
