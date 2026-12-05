# Flat completion preserves the residue resolution homology

Let $(R,\mathfrak m)$ be a complete regular Noetherian local ring. Let $N$ be a flat $R$-module. Choose a finite free resolution $F_\bullet\to R/\mathfrak m$ and write its syzygies as $K_0=R/\mathfrak m$ and $0\to K_i\to F_{i-1}\to K_{i-1}\to0$. Then $L_s(K_i\otimes_R N)=0$ for $s>0$ and $i\ge0$, and $L_0(F_\bullet\otimes_R N)$ has no homology in positive degrees.

## Proof sketch

Tensor each syzygy sequence with flat N. Every $F_i\otimes_R N$ is flat, so its positive Tor with each $R/\mathfrak m^a$ vanishes, and the derived-completion Tor-limit sequence gives higher acyclicity. The base $K_0\otimes_R N$ is annihilated by $\mathfrak m$, hence adically complete, and higher derived completion vanishes on ordinary adic completions. In the long exact derived-completion sequence, L_(s+1)(K_(i-1)⊗N)≅L_s(K_i⊗N) for s>0 and the L1 term controls injectivity of L0(K_i⊗N)→L0(F_(i-1)⊗N). Induction gives exact completed syzygy sequences and the homology assertion.

## Depends on

- [Regular local ring](../../../../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Derived maximal-ideal completion of modules](../../../../../../RingTheory/local-rings/adic-completion/derived-completion-of-regular-local-modules.md)
- [module](../../../../../../Algebra/modules/module.md)

## Proof depends on

- [The derived-complete module reflector over a regular local ring](../../../../../../RingTheory/local-rings/adic-completion/regular-local-derived-completion-reflector.md)

## Expansion

Separate the finite free Koszul resolution of the residue field, the long exact sequence of the left derived completion functors, and the dimension-shifting maps on the tensored syzygy sequences.

## Sources

- Tobias Barthel and Martin Frankland, Completed power operations for Morava E-theory, Algebraic & Geometric Topology 15 (2015), 2065–2131, DOI 10.2140/agt.2015.15.2065. — [checked edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Proposition A.15 proof, p. 2123, printed finite-free resolution and dimension-shifting argument.
