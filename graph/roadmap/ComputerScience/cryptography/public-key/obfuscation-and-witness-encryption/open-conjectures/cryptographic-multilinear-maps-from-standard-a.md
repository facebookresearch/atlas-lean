# Cryptographic Multilinear Maps from Standard Assumptions

For some fixed $k\ge 3$, can one construct a $k$-linear map on cryptographic groups in which the $k$-linear decisional Diffie–Hellman problem is hard, with security proved from a standard assumption such as LWE, factoring or a discrete-logarithm-type assumption?

**Question.** Following Boneh and Silverberg, a $k$-multilinear map generator is a probabilistic polynomial-time algorithm that on input $1^\lambda$ outputs descriptions of cyclic groups $G$ and $G_T$ of the same prime order $p$ with efficient group operations, a generator $g$ of $G$, and an efficiently computable map $e:G^k\to G_T$ such that

$$
e(g^{a_1},\dots,g^{a_k})=e(g,\dots,g)^{a_1a_2\cdots a_k}\quad\text{for all }a_1,\dots,a_k\in\mathbb{Z},
$$

and $e(g,\dots,g)\ne 1$. The $k$-multilinear decisional Diffie–Hellman assumption says that for uniform $a_1,\dots,a_{k+1},r\in\mathbb{Z}_p$ no probabilistic polynomial-time algorithm distinguishes $(g,g^{a_1},\dots,g^{a_{k+1}},e(g,\dots,g)^{a_1\cdots a_{k+1}})$ from $(g,g^{a_1},\dots,g^{a_{k+1}},e(g,\dots,g)^{r})$ with non-negligible advantage in $\lambda$. Is there, for some $k\ge 3$, a generator for which this assumption is proved by a polynomial-time reduction from a standard falsifiable assumption, such as the hardness of LWE, of factoring, or of a Diffie–Hellman-type problem in groups without multilinear structure? This decisional assumption in the cyclic-group model is the main target. Two related targets are distinct questions and are not equivalent to it: (i) the computational $k$-multilinear Diffie–Hellman assumption, that no probabilistic polynomial-time algorithm computes $e(g,\dots,g)^{a_1\cdots a_{k+1}}$ from $(g,g^{a_1},\dots,g^{a_{k+1}})$ with non-negligible probability, which the decisional assumption implies but which is not known to imply it; and (ii) graded encoding schemes of degree $k\ge 3$, whose encodings are randomized and non-unique rather than elements of groups related by a map $e$, so that a secure graded encoding scheme need not yield a $k$-multilinear map generator as above. For $k=2$ pairings on elliptic curves give candidate bilinear maps, and $k=1$ is ordinary Diffie–Hellman.

## Depends on

- [Bilinear group interfaces](../../../security-games/bilinear-groups-and-pairing-based-assumptions/bilinear-group-data.md)

## Proof depends on

None.

## What would settle it

A $k$-multilinear map generator for some $k\ge 3$, in the cyclic-group model above, together with a reduction from a standard assumption to its $k$-multilinear decisional Diffie–Hellman assumption settles the main question positively. A generator proved secure only under the computational assumption, or a graded encoding scheme of degree $k\ge 3$ proved secure from a standard assumption, settles only the corresponding weaker or different target. A negative answer would be a barrier: a proof that no construction of a specified kind (for example, from algebraic geometry in a natural way, or with a black-box reduction) can be secure under a falsifiable assumption.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Boneh and Silverberg pose the question, describe applications, and give evidence that such maps are unlikely to arise naturally from algebraic geometry. Candidate graded encodings (Garg, Gentry and Halevi from ideal lattices, and later candidates over the integers and from graphs) have no reduction to standard assumptions, and many of their uses were broken by zeroizing attacks. Indistinguishability obfuscation, an original motivation, is now known from well-founded assumptions by routes that avoid multilinear maps of degree $k\ge 3$ (see [indistinguishability obfuscation from LWE, LPN over F_p, local PRGs and SXDH](../obfuscation-from-well-founded-assumptions/jls-main-theorem.md)).

## Sources

- D. Boneh and A. Silverberg, "Applications of multilinear forms to cryptography", *Contemporary Mathematics* 324 (2003), [IACR ePrint 2002/080](https://eprint.iacr.org/2002/080).
- S. Garg, C. Gentry and S. Halevi, "Candidate multilinear maps from ideal lattices", EUROCRYPT 2013, [IACR archive](https://www.iacr.org/archive/eurocrypt2013/78810001/78810001.pdf).
