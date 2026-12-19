# Cryptographic hardness of learning intersections of halfspaces

Assuming worst-case hardness of standard lattice problems, intersections of $n^\epsilon$ halfspaces over $\{0,1\}^n$ are not efficiently PAC learnable by any representation, and neither are polynomial-size depth-2 threshold circuits.

Consider PAC learning (distribution-free, improper) of intersections of $n^{\epsilon}$ halfspaces on $\{0,1\}^n$, for a constant $\epsilon > 0$.

**Theorem (Klivans-Sherstov).** (i) If there is a polynomial-time PAC learner for intersections of $n^{\epsilon}$ halfspaces, then there is a polynomial-time classical algorithm for the $\tilde O(n^{1.5})$-unique shortest vector problem ($\tilde O(n^{1.5})$-uSVP). (ii) The same conclusion holds for intersections of $n^\epsilon$ light halfspaces (integer weights of polynomial magnitude), and moreover such a learner yields polynomial-time quantum algorithms for $\tilde O(n^{1.5})$-SVP and $\tilde O(n^{1.5})$-SIVP, via Regev's quantum reduction. (iii) Analogous hardness holds for depth-two polynomial-size circuits of majority gates. These lattice problems are believed hard, so the classes are not efficiently PAC learnable under these assumptions.

## Expansion

Lattice-based public-key cryptosystems (Ajtai-Dwork, Regev) have decryption functions that, for fixed private keys, can be computed by intersections of few halfspaces on suitably encoded ciphertexts; an efficient learner for such intersections, given labeled encryptions as examples, would predict decryptions of fresh ciphertexts with nontrivial advantage, breaking semantic security and hence the lattice assumption. The technical core shows the decryption maps lie in $\mathcal{C}_{n,\epsilon}$ via a low-degree polynomial threshold representation of modular reduction. A good expansion adds pages for lattice-based encryption, the representation of decryption by intersections of halfspaces and the learning-to-distinguishing reduction.

## Depends on

- [Cryptographic hardness of (improper) PAC learning](../cryptographic-hardness-of-pac-learning.md)
- [VC dimension of halfspaces](../../sample-complexity-and-combinatorial-dimensions/vc-sample-complexity-and-epsilon-nets/vc-dimension-of-halfspaces.md)

## Proof depends on

- [Cryptographic hardness of (improper) PAC learning](../cryptographic-hardness-of-pac-learning.md)
- [Regev's public-key encryption from learning with errors](../../../../cryptography/public-key/hardness-assumptions/regev-s-public-key-encryption-from-learning.md)

## Sources

- Adam R. Klivans, Alexander A. Sherstov, *Cryptographic hardness for learning intersections of halfspaces*, Journal of Computer and System Sciences 75(1) (2009), Theorems 1.1 and 1.2 (cryptographic hardness for intersections of halfspaces and depth-2 threshold circuits). <https://doi.org/10.1016/j.jcss.2008.07.008>
