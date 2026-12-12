# Cryptographic hardness of learning intersections of halfspaces

Klivans and Sherstov proved that, if Regev's lattice-based public-key cryptosystem is secure, intersections of polynomially many halfspaces on the Boolean cube are not efficiently PAC learnable, even by improper learners.

**Theorem (Klivans–Sherstov, 2009).** Assume that Regev's public-key cryptosystem based on the unique shortest vector problem is secure against polynomial-time adversaries, which holds if the $\tilde O(n^{1.5})$-approximate unique shortest vector problem ($\tilde O(n^{1.5})$-uSVP) has no polynomial-time algorithm. Then for every constant $\varepsilon > 0$ there is no algorithm that PAC learns the class of intersections of $n^{\varepsilon}$ halfspaces over $\{0,1\}^n$ in time polynomial in $n$, $1/\varepsilon_{\mathrm{acc}}$ and $1/\delta$, where the learner may output any hypothesis evaluable in polynomial time. Consequently, polynomial-size depth-two circuits of threshold gates (with a threshold gate at the top and polynomially many threshold gates at the bottom) are not efficiently PAC learnable under the same assumption.

## Expansion

The reduction follows the standard cryptographic paradigm: if a concept class can compute the decryption functions of a public-key cryptosystem, an efficient learner yields an attack. Klivans and Sherstov show that, after a suitable encoding of ciphertexts as Boolean strings, every decryption function of Regev's uSVP-based cryptosystem is computed by an intersection of $n^{\varepsilon}$ halfspaces (for an appropriate polynomial relation between the security parameter and $n$). Encryptions of random bits under the public key provide labeled examples drawn from a samplable distribution, so a learner with error noticeably below $1/2$ distinguishes encryptions of $0$ and $1$, contradicting security.

Key unstated prerequisites needed before this node is ready for formalization:

- Regev's uSVP-based public-key cryptosystem and the reduction of its security to $\tilde O(n^{1.5})$-uSVP.
- Representation of the decryption function by an intersection of halfspaces on Boolean encodings.
- The reduction from efficient improper PAC learning of decryption functions to breaking a public-key cryptosystem.

## Depends on

- [Cryptographic hardness of (improper) PAC learning](../pac-learning/computational-complexity-of-learning/cryptographic-hardness-of-pac-learning.md)

## Proof depends on

- [Cryptographic hardness of (improper) PAC learning](../pac-learning/computational-complexity-of-learning/cryptographic-hardness-of-pac-learning.md)

## Sources

- A. R. Klivans and A. A. Sherstov, "Cryptographic hardness for learning intersections of halfspaces", Journal of Computer and System Sciences 75(1) (2009), 2–12, [doi:10.1016/j.jcss.2008.07.008](https://doi.org/10.1016/j.jcss.2008.07.008) (main theorem on intersections of halfspaces and its corollary for depth-two threshold circuits).
