# Algebraic completeness of inner-product argument folding

Each recursive folding step of the discrete-logarithm inner-product argument maps a valid length-$2n'$ instance and witness identically to a valid length-$n'$ instance and witness for every nonzero challenge $x$.

Let $\mathbb{G}$ be a group of prime order $p$, $n = 2n'$ with $n' \ge 1$, $\vec{g}, \vec{h} \in \mathbb{G}^n$, $u \in \mathbb{G}$, and $\vec{a}, \vec{b} \in \mathbb{F}_p^n$. Suppose

$$
P = \vec{g}^{\vec{a}} \vec{h}^{\vec{b}} u^{\langle \vec{a}, \vec{b} \rangle}, \qquad L = \vec{g}_R^{\vec{a}_L} \vec{h}_L^{\vec{b}_R} u^{\langle \vec{a}_L, \vec{b}_R \rangle}, \qquad R = \vec{g}_L^{\vec{a}_R} \vec{h}_R^{\vec{b}_L} u^{\langle \vec{a}_R, \vec{b}_L \rangle}.
$$

Then for every $x \in \mathbb{F}_p^\times$, the folded vectors $\vec{a}' = x \vec{a}_L + x^{-1} \vec{a}_R$, $\vec{b}' = x^{-1} \vec{b}_L + x \vec{b}_R$, and folded generators $\vec{g}' = \vec{g}_L^{x^{-1}} \circ \vec{g}_R^x$, $\vec{h}' = \vec{h}_L^x \circ \vec{h}_R^{x^{-1}}$ satisfy

$$
L^{x^2} P R^{x^{-2}} = (\vec{g}')^{\vec{a}'} (\vec{h}')^{\vec{b}'} u^{\langle \vec{a}', \vec{b}' \rangle}.
$$

By induction on $k = \log_2 n$, the inner-product argument has perfect completeness.

## Proof sketch

Expand each of the three factors on the right-hand side:

$$
(\vec{g}')^{\vec{a}'} = \vec{g}_L^{\vec{a}_L + x^{-2} \vec{a}_R} \vec{g}_R^{x^2 \vec{a}_L + \vec{a}_R}, \qquad (\vec{h}')^{\vec{b}'} = \vec{h}_L^{\vec{b}_L + x^2 \vec{b}_R} \vec{h}_R^{x^{-2} \vec{b}_L + \vec{b}_R},
$$

and for the inner product,

$$
\langle \vec{a}', \vec{b}' \rangle = x^2 \langle \vec{a}_L, \vec{b}_R \rangle + \langle \vec{a}_L, \vec{b}_L \rangle + \langle \vec{a}_R, \vec{b}_R \rangle + x^{-2} \langle \vec{a}_R, \vec{b}_L \rangle.
$$

Collecting powers of $x^2$, $1$, and $x^{-2}$ yields $L^{x^2} P R^{x^{-2}}$ identically.

## Depends on

- [Discrete-logarithm inner-product argument (IPA) protocol](inner-product-argument-protocol.md)

## Proof depends on

- [Discrete-logarithm inner-product argument (IPA) protocol](inner-product-argument-protocol.md)

## Sources

- B. Bünz, J. Bootle, D. Boneh, A. Poelstra, P. Wuille, and G. Maxwell, "Bulletproofs: Short Proofs for Confidential Transactions and More", *IEEE Symposium on Security and Privacy 2018*, Section 3 ([DOI 10.1109/sp.2018.00020](https://doi.org/10.1109/sp.2018.00020)).
