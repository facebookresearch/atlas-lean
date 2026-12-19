# Isogenous elliptic curves over a finite field have the same number of points

If there is a nonzero isogeny between two elliptic curves over a finite field that is defined over that field, the curves have the same number of rational points.

Let $\mathbb{F}_q$ be a finite field and $E$, $E'$ elliptic curves over $\mathbb{F}_q$. If there is a nonzero [isogeny](isogeny-of-elliptic-curves.md) $E\to E'$ defined over $\mathbb{F}_q$, then

$$
\#E(\mathbb{F}_q)=\#E'(\mathbb{F}_q),
$$

equivalently their [Frobenius traces](../point-counts-and-frobenius-traces/frobenius-trace.md) $a_q=q+1-\#E(\mathbb{F}_q)$ agree.

## Proof sketch

On $E(\overline{\mathbb{F}}_q)$ the points fixed by the $q$-power Frobenius $\pi_q$ are exactly $E(\mathbb F_q)$, including the point at infinity. Thus the geometric kernel of $\pi_q-[1]$ is $E(\mathbb F_q)$. This map is nonzero and separable by the preceding result, so its degree is the size of its geometric kernel. Because $\varphi$ is defined over $\mathbb F_q$, it commutes with the two Frobenius maps: $\pi'_q\circ\varphi=\varphi\circ\pi_q$. Subtracting $\varphi$ gives $(\pi'_q-[1])\circ\varphi=\varphi\circ(\pi_q-[1])$. The degrees of these composites are equal, and cancelling the positive degree of $\varphi$ proves equality of the two point counts. The argument does not require $\varphi$ itself to be separable.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)

- [Separability of m + nπ_q](separability-of-m-plus-n-frobenius.md)

## Proof depends on

- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md)
- [Degrees of isogenies multiply under composition](degree-is-multiplicative.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.7.4 and its proof.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, [arXiv:1711.04062v1](https://arxiv.org/abs/1711.04062v1) (2017), Theorem 13 (one direction).
