# Discrete-logarithm inner-product argument (IPA) protocol

The discrete-logarithm inner-product argument proves $\langle \vec{a}, \vec{b} \rangle = c$ for committed length-$2^k$ vectors in $k$ recursive halving rounds using $2k + 2$ group and field elements of communication.

Let $\mathbb{G}$ be a cyclic group of prime order $p$, let $k \ge 0$ and $n = 2^k$, and let $\vec{g}, \vec{h} \in (\mathbb{G} \setminus \{1\})^n$ and $u \in \mathbb{G} \setminus \{1\}$ be publicly sampled independent generators. The *inner-product relation* is

$$
\mathcal{R}_{\mathrm{IPA}} = \Bigl\{ \bigl((\vec{g}, \vec{h}, u, P),\, (\vec{a}, \vec{b})\bigr) : \vec{a}, \vec{b} \in \mathbb{F}_p^n,\; P = \vec{g}^{\vec{a}} \vec{h}^{\vec{b}} u^{\langle \vec{a}, \vec{b} \rangle} \Bigr\},
$$

where $\vec{g}^{\vec{a}} = \prod_{i=1}^n g_i^{a_i}$. The public-coin recursive protocol $\mathsf{IPA}$ operates as follows:

- **Base case ($n = 1$).** The prover sends $(a, b) \in \mathbb{F}_p^2$; the verifier accepts if and only if $P = g_1^a h_1^b u^{ab}$.
- **Recursive step ($n = 2n' > 1$).** Split each length-$n$ vector into left and right halves of length $n'$. The prover computes the cross-term scalars $c_L = \langle \vec{a}_L, \vec{b}_R \rangle$ and $c_R = \langle \vec{a}_R, \vec{b}_L \rangle$ and sends

$$
L = \vec{g}_R^{\vec{a}_L} \vec{h}_L^{\vec{b}_R} u^{c_L}, \qquad R = \vec{g}_L^{\vec{a}_R} \vec{h}_R^{\vec{b}_L} u^{c_R}.
$$

The verifier sends a uniform nonzero challenge $x \leftarrow \mathbb{F}_p^\times$. Both parties set $\vec{g}' = \vec{g}_L^{x^{-1}} \circ \vec{g}_R^x$, $\vec{h}' = \vec{h}_L^x \circ \vec{h}_R^{x^{-1}}$, and $P' = L^{x^2} P R^{x^{-2}}$; the prover sets $\vec{a}' = x \vec{a}_L + x^{-1} \vec{a}_R$ and $\vec{b}' = x^{-1} \vec{b}_L + x \vec{b}_R$, and they recurse on instance $(\vec{g}', \vec{h}', u, P')$ of length $n'$. Total prover communication is $2k$ group elements and $2$ field elements.

## Depends on

- [Binding of Pedersen vector commitments from discrete logarithm](pedersen-vector-commitment-binding.md)
- [Interactive arguments](../../interactive-arguments.md)

## Proof depends on

- [Binding of Pedersen vector commitments from discrete logarithm](pedersen-vector-commitment-binding.md)
- [Interactive arguments](../../interactive-arguments.md)

## Sources

- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Protocol 2 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
- J. Bootle, A. Cerulli, P. Chaidos, J. Groth, and C. Petit, "Efficient Zero-Knowledge Arguments for Arithmetic Circuits in the Discrete Log Setting", *EUROCRYPT 2016*, LNCS 9666, Section 4 ([DOI 10.1007/978-3-662-49896-5_12](https://doi.org/10.1007/978-3-662-49896-5_12)).
