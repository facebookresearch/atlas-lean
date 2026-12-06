# One-bit inner-product public-coin protocol for equality

The one-bit inner-product public-coin protocol for $\mathrm{EQ}_n$ uses $n$ shared random bits $r \in \{0,1\}^n$: Alice sends $\langle x, r \rangle \bmod 2$ (one bit), and Bob compares with $\langle y, r \rangle \bmod 2$ to decide equality.

## Definition

Let $n \in \mathbb{N}$. The *one-bit inner-product public-coin protocol* $\Pi_{\mathrm{IP}, n}$ for $\mathrm{EQ}_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ takes its public random string $r = (r_1, \dots, r_n)$ uniformly from $R = \{0,1\}^n$ (using $n$ shared random bits). On inputs $(x, y) \in \{0,1\}^n \times \{0,1\}^n$ and shared string $r$:

1. Alice computes the $\mathbb{F}_2$ inner product

$$
a_r(x) = \langle x, r \rangle \bmod 2 = \sum_{i=1}^{n} x_i r_i \bmod 2 \in \{0,1\}
$$

and sends the single bit $a_r(x)$ to Bob.

2. Bob computes $b_r(y) = \langle y, r \rangle \bmod 2$ and sends the decision bit $\mathbf{1}[a_r(x) = b_r(y)]$ so both parties reach a leaf labelled by that bit.

For $n = 0$, the empty sum is $0$, so $a_r(x) = b_r(y) = 0$ and the protocol outputs $1$. Alice sends $1$ bit (total leaf-labelled protocol depth $2$). Unlike the full random-function hash protocol, $\Pi_{\mathrm{IP}, n}$ uses only $n$ shared random bits rather than $2^n$.

## Depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Public-coin randomized protocol](../randomized-communication-protocols/public-coin-protocol.md)

## Proof depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Public-coin randomized protocol](../randomized-communication-protocols/public-coin-protocol.md)

## Background

- [Random-hash protocol for equality](../randomized-communication-protocols/eq-hash-protocol.md): Full random-function hash protocol for equality using $k \cdot 2^n$ random bits.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 3.2, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- A. Rao and A. Yehudayoff, *Communication Complexity and Applications*, Cambridge University Press, 2020, Chapter 3, Section 3.1, [https://doi.org/10.1017/9781108671644](https://doi.org/10.1017/9781108671644).
