# Key generation for the two-party tree DPF

Fix a security parameter $\lambda\ge 1$, an input length $n\ge 1$ and a point function with target $\alpha\in\{0,1\}^n$ and value $\beta$ in a finite abelian group $\mathbb G$ given as a product of cyclic groups. Use a polynomial-time pseudorandom generator $G:\{0,1\}^\lambda\to\{0,1\}^{2(\lambda+1)}$ and a conversion $C:\{0,1\}^\lambda\to\mathbb G$.

The algorithm $\mathrm{Gen}^{\bullet}(1^\lambda,\alpha,\beta,\mathbb G)$ starts party $b\in\{0,1\}$ at a label $(s_b^{(0)},t_b^{(0)})$. The two seeds are independent uniform $\lambda$-bit strings and $t_b^{(0)}=b$.

At each level $i=1,\ldots,n$, parse $G(s_b^{(i-1)})$ as $(a_{b,0},v_{b,0},a_{b,1},v_{b,1})$ for each party. Here $a_{b,d}$ is a $\lambda$-bit seed and $v_{b,d}$ a bit for direction $d$ (left $0$, right $1$). Write $k=\alpha_i$ and $\ell=1-k$. The shared correction word $W_i=(w,c_0,c_1)$ is

$$
w=a_{0,\ell}\oplus a_{1,\ell},\qquad
c_d=v_{0,d}\oplus v_{1,d}\oplus [d=k]\quad(d=0,1),
$$

where brackets denote a truth bit and $\oplus$ denotes bitwise exclusive or. Continue both paths in direction $k$ with

$$
(s_b^{(i)},t_b^{(i)})=
(a_{b,k}\oplus t_b^{(i-1)}w,\ v_{b,k}\oplus t_b^{(i-1)}c_k).
$$

Multiplying by a bit selects the indicated value for one and zero for zero. The final correction is a group element

$$
W_{n+1}=(-1)^{t_1^{(n)}}\bigl(\beta-C(s_0^{(n)})+C(s_1^{(n)})\bigr).
$$

Return $(K_0,K_1)$, where $K_b$ consists of $s_b^{(0)}$ followed by the common words $W_1,\ldots,W_{n+1}$.

## Depends on

- [Function secret sharing and distributed point functions](function-secret-sharing.md)
- [Asymptotic PRG security relative to a class of distinguishers](../../symmetric-key/pseudorandom-generators/prgsecure.md)
- [Converting a tree DPF seed to a group element](tree-dpf-group-conversion.md)

## Proof depends on

None.

## Sources

- Elette Boyle, Niv Gilboa and Yuval Ishai, *Function Secret Sharing: Improvements and Extensions*, [authors' full version, 7 May 2020](https://tzin.bgu.ac.il/~gilboan/publications/FSS-CCS-full.pdf) (version read), §2, pp. 4–5 (parameters), §3.2.2, p. 9, footnote 2 (fixed root bits), Figure 1, p. 10 (key generation). ACM CCS 2016, DOI 10.1145/2976749.2978429 (not read; unverified).
